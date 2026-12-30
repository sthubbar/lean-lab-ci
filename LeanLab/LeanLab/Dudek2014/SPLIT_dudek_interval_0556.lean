import LeanLab.Dudek2014.Novelty1612

/-!
Split of `dudek_interval_0556` into seven endpoint inequalities and proved helper lemmas.

The route has two parts. Below `x = 200` the prime `p` is taken below `x` and the real
quantity `x - 0.556 √x log x` is strictly increasing in `x`, so it suffices to check the
next prime at the right endpoint of each interval. The endpoint checks reduce to seven
numeric lower bounds on `0.556 √q log q` for the primes `q = 3, 5, 11, 23, 47, 500, 67000`.
From `x = 5` on the floor-tier argument works whenever the gap bound at the start of the
range is at most `0.556 √t log t`, and the same seven bounds supply each tier. Above
`x = 67000` the huge maximal gap hypothesis supplies the gap bound 1477.
-/

namespace LeanLab.Dudek2014.Novelty1612

open LeanLab.Dudek2014

open Real

/-- The generic floor-tier transfer for a constant `c ≥ 0`: if every `n` in the range has
a prime `p ≤ n` within `g` and `g ≤ c √t log t`, then `(x - c √x log x, x]` contains a
prime for every `x` in the range. -/
private theorem tier1_c (c : ℝ) (t T g : ℕ) (ht : 1 ≤ t) (hc : 0 ≤ c)
    (hg : (g : ℝ) ≤ c * √(t : ℝ) * Real.log t)
    (hscan : ∀ n, t ≤ n → n ≤ T → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + g) :
    ∀ x : ℝ, (t : ℝ) ≤ x → x < T + 1 → PrimeInC c x := by
  intro x htx hxT
  have hx0 : 0 ≤ x := le_trans (by positivity) htx
  set n := ⌊x⌋₊ with hn
  have htn : t ≤ n := Nat.le_floor htx
  have hnT : n ≤ T := by
    have : n < T + 1 := by
      rw [hn, Nat.floor_lt hx0]; exact_mod_cast hxT
    omega
  obtain ⟨p, hp, hpn, hnp⟩ := hscan n htn hnT
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : x < n + 1 := Nat.lt_floor_add_one x
    have h2 : ((n : ℕ) : ℝ) + 1 ≤ (p : ℝ) + g := by exact_mod_cast hnp
    have h3 : √(t : ℝ) * Real.log t ≤ √x * Real.log x :=
      sqrtlog_mono (by exact_mod_cast ht) htx
    have h4 : c * (√(t : ℝ) * Real.log t) ≤ c * (√x * Real.log x) :=
      mul_le_mul_of_nonneg_left h3 hc
    have h5 : (g : ℝ) ≤ c * (√(t : ℝ) * Real.log t) := by
      simpa [mul_assoc] using hg
    nlinarith
  · calc (p : ℝ) ≤ n := by exact_mod_cast hpn
      _ ≤ x := Nat.floor_le hx0

/-- Derivative of the small-range height `x - 0.556 √x log x`. -/
private theorem small_height_hasDerivAt (x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt (fun y : ℝ => y - 0.556 * (√y * Real.log y))
      (1 - 0.556 * ((2 + Real.log x) / (2 * √x))) x := by
  have hx0 : 0 < x := by linarith
  have h := (hasDerivAt_id x).sub ((hasDerivAt_sqrt_mul_log (ne_of_gt hx0)).const_mul 0.556)
  have hfun : (fun y : ℝ => y - 0.556 * (√y * Real.log y))
      = (id - fun y : ℝ => 0.556 * (√y * Real.log y)) := by
    ext y
    simp
  rw [hfun]
  exact h

/-- The height `x - 0.556 √x log x` has positive derivative for `x ≥ 1`. -/
private theorem small_height_deriv_pos (x : ℝ) (hx : 1 ≤ x) :
    0 < deriv (fun y : ℝ => y - 0.556 * (√y * Real.log y)) x := by
  rw [(small_height_hasDerivAt x hx).deriv]
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x = 2 * Real.log (√x) := by
    rw [Real.log_sqrt (le_of_lt hx0)]
    ring
  have hsub : Real.log (√x) ≤ √x - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlogx_le : Real.log x ≤ 2 * √x - 2 := by linarith
  have hratio : (2 + Real.log x) / (2 * √x) ≤ 1 := by
    have hpos : 0 < 2 * √x := by positivity
    rw [div_le_one hpos]
    linarith
  have hratio0 : 0 ≤ (2 + Real.log x) / (2 * √x) := by
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx
    positivity
  have hmul : 0.556 * ((2 + Real.log x) / (2 * √x)) ≤ 0.556 := by
    have := mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ 0.556 by norm_num)
    linarith
  linarith

/-- The small-range height is strictly increasing on `[1, ∞)`. -/
private theorem small_height_strictMono :
    StrictMonoOn (fun y : ℝ => y - 0.556 * (√y * Real.log y)) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ)) ?_ ?_
  · have hid : ContinuousOn (fun y : ℝ => y) (Set.Ici 1) := continuous_id.continuousOn
    have hsqrt : ContinuousOn (fun y : ℝ => √y) (Set.Ici 1) :=
      Real.continuous_sqrt.continuousOn
    have hlog : ContinuousOn (fun y : ℝ => Real.log y) (Set.Ici 1) := by
      refine Real.continuousOn_log.mono ?_
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hy1 : 1 ≤ y := hy
      linarith
    have hfun : (fun y : ℝ => y - 0.556 * (√y * Real.log y))
        = ((fun y : ℝ => y) - fun y : ℝ => 0.556 * (√y * Real.log y)) := by
      ext y
      simp
    rw [hfun]
    exact hid.sub ((hsqrt.mul hlog).const_mul 0.556)
  · intro x hx
    rw [interior_Ici] at hx
    simp only [Set.mem_Ioi] at hx
    exact small_height_deriv_pos x (le_of_lt hx)

/-- Finite prime-gap check on `[23, 46]` with bound 6, from the kernel scan. -/
private theorem scan_gap6_23_46 :
    ∀ n : ℕ, 23 ≤ n → n ≤ 46 → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + 6 := by
  intro n h1 h2
  exact scan_use (g := 6) (fuel := 24) (n0 := 23) (last := 23)
    (by decide +kernel) (by norm_num) (by decide +kernel) n h1 (by omega)

/-- Finite prime-gap check on `[200, 499]` with bound 14, from the kernel scan. -/
private theorem scan_gap14_200_499 :
    ∀ n : ℕ, 200 ≤ n → n ≤ 499 → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p + 14 := by
  intro n h1 h2
  exact scan_use (g := 14) (fuel := 300) (n0 := 200) (last := 199)
    (by decide +kernel) (by norm_num) (by decide +kernel) n h1 (by omega)

/-- LEAF 1 of the split: the endpoint inequality `1 ≤ 0.556 √3 log 3`, which puts the
height below `2` at the right endpoint `3` of the first interval `[2, 3)`. -/
theorem leaf_sqrt3_log3_ge_one :
    (1 : ℝ) ≤ 0.556 * (√(3 : ℝ) * Real.log 3) := by
  have h1 : (1.732 : ℝ) ≤ √(3 : ℝ) := sqrt_ge (by norm_num) (by norm_num)
  have h3 := log_ge_of_pow (b := 3) (j := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h1 h3 ⊢
  nlinarith

/-- LEAF 2 of the split: the tight endpoint inequality `2 ≤ 0.556 √5 log 5`, which puts
the height below `3` on `[3, 5)` and starts the floor tier on `[5, 7)`. -/
theorem leaf_sqrt5_log5_ge_two :
    (2 : ℝ) ≤ 0.556 * (√(5 : ℝ) * Real.log 5) := by
  have h1 : (2.236 : ℝ) ≤ √(5 : ℝ) := sqrt_ge (by norm_num) (by norm_num)
  have h3 := log_ge_of_pow (b := 5) (j := 28) (k := 65) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h1 h3 ⊢
  nlinarith

/-- LEAF 3 of the split: the endpoint inequality `4 ≤ 0.556 √11 log 11`, which puts the
height below `7` on `[7, 11)` and starts the gap-4 tier on `[11, 23)`. -/
theorem leaf_sqrt11_log11_ge_four :
    (4 : ℝ) ≤ 0.556 * (√(11 : ℝ) * Real.log 11) := by
  have h1 : (3.316 : ℝ) ≤ √(11 : ℝ) := sqrt_ge (by norm_num) (by norm_num)
  have h3 := log_ge_of_pow (b := 11) (j := 3) (k := 10) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h1 h3 ⊢
  nlinarith

/-- LEAF 4 of the split: the inequality `6 ≤ 0.556 √23 log 23`, starting the gap-6 tier
on `[23, 47)`. -/
theorem leaf_sqrt23_log23_ge_six :
    (6 : ℝ) ≤ 0.556 * (√(23 : ℝ) * Real.log 23) := by
  have h1 : (4.795 : ℝ) ≤ √(23 : ℝ) := sqrt_ge (by norm_num) (by norm_num)
  have h3 := log_ge_of_pow (b := 23) (j := 2) (k := 9) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h1 h3 ⊢
  nlinarith

/-- LEAF 5 of the split: the inequality `14 ≤ 0.556 √47 log 47`, starting the gap-14
tier on `[47, 500)`. -/
theorem leaf_sqrt47_log47_ge_fourteen :
    (14 : ℝ) ≤ 0.556 * (√(47 : ℝ) * Real.log 47) := by
  have h1 : (6.855 : ℝ) ≤ √(47 : ℝ) := sqrt_ge (by norm_num) (by norm_num)
  have h3 := log_ge_of_pow (b := 47) (j := 2) (k := 11) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h1 h3 ⊢
  nlinarith

/-- LEAF 6 of the split: the inequality `72 ≤ 0.556 √500 log 500`, starting the gap-72
tier on `[500, 67001)`. -/
theorem leaf_sqrt500_log500_ge_72 :
    (72 : ℝ) ≤ 0.556 * (√(500 : ℝ) * Real.log 500) := by
  have h1 : (22.36 : ℝ) ≤ √(500 : ℝ) := sqrt_ge (by norm_num) (by norm_num)
  have h3 := log_ge_of_pow (b := 500) (j := 2) (k := 17) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h1 h3 ⊢
  nlinarith

/-- LEAF 7 of the split: the inequality `1477 ≤ 0.556 √67000 log 67000`, starting the
gap-1477 tier on `[67000, 3999999999999999761)`. -/
theorem leaf_sqrt67000_log67000_ge_1477 :
    (1477 : ℝ) ≤ 0.556 * (√(67000 : ℝ) * Real.log 67000) := by
  have h1 : (258 : ℝ) ≤ √(67000 : ℝ) := sqrt_ge (by norm_num) (by norm_num)
  have h3 := log_ge_of_pow (b := 67000) (j := 1) (k := 16) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h1 h3 ⊢
  nlinarith

/-- Assembly of the split: the seven endpoint inequalities and the finite scans give
`dudek_interval_0556_split`. -/
theorem dudek_interval_0556_split (hG : MaxGap1476) :
    ∀ x : ℝ, 2 ≤ x → x < 3999999999999999761 → PrimeInC 0.556 x := by
  intro x h2 hx
  rcases lt_or_ge x 5 with h5 | h5
  · rcases lt_or_ge x 3 with h3 | h3
    · refine ⟨2, Nat.prime_two, ?_, by exact_mod_cast h2⟩
      have hmemx : x ∈ Set.Ici (1 : ℝ) := by simp; linarith
      have hmem3 : (3 : ℝ) ∈ Set.Ici (1 : ℝ) := by simp
      have hlt := small_height_strictMono hmemx hmem3 h3
      have h3le : (3 : ℝ) - 0.556 * (√(3 : ℝ) * Real.log 3) ≤ 2 := by
        linarith [leaf_sqrt3_log3_ge_one]
      have h2lt' : x - 0.556 * (√x * Real.log x) < 2 := by linarith
      have h2lt : x - 0.556 * √x * Real.log x < 2 := by
        rw [show x - 0.556 * √x * Real.log x = x - 0.556 * (√x * Real.log x) by ring]
        exact h2lt'
      simpa using h2lt
    · refine ⟨3, Nat.prime_three, ?_, by exact_mod_cast h3⟩
      have hmemx : x ∈ Set.Ici (1 : ℝ) := by simp; linarith
      have hmem5 : (5 : ℝ) ∈ Set.Ici (1 : ℝ) := by simp
      have hlt := small_height_strictMono hmemx hmem5 h5
      have h5le : (5 : ℝ) - 0.556 * (√(5 : ℝ) * Real.log 5) ≤ 3 := by
        linarith [leaf_sqrt5_log5_ge_two]
      have h3lt' : x - 0.556 * (√x * Real.log x) < 3 := by linarith
      have h3lt : x - 0.556 * √x * Real.log x < 3 := by
        rw [show x - 0.556 * √x * Real.log x = x - 0.556 * (√x * Real.log x) by ring]
        exact h3lt'
      simpa using h3lt
  rcases lt_or_ge x 7 with h7 | h7
  · refine tier1_c 0.556 5 6 2 (by norm_num) (by norm_num) ?_
      (fun n h1 h2 => scan_use (by decide +kernel) le_rfl scan_5 n h1 (by omega))
      x (by exact_mod_cast h5) (by norm_num; linarith)
    simpa [mul_assoc] using leaf_sqrt5_log5_ge_two
  rcases lt_or_ge x 11 with h11 | h11
  · refine ⟨7, Nat.prime_seven, ?_, by exact_mod_cast h7⟩
    have hmemx : x ∈ Set.Ici (1 : ℝ) := by simp; linarith
    have hmem11 : (11 : ℝ) ∈ Set.Ici (1 : ℝ) := by simp
    have hlt := small_height_strictMono hmemx hmem11 h11
    have h11le : (11 : ℝ) - 0.556 * (√(11 : ℝ) * Real.log 11) ≤ 7 := by
      linarith [leaf_sqrt11_log11_ge_four]
    have h7lt' : x - 0.556 * (√x * Real.log x) < 7 := by linarith
    have h7lt : x - 0.556 * √x * Real.log x < 7 := by
      rw [show x - 0.556 * √x * Real.log x = x - 0.556 * (√x * Real.log x) by ring]
      exact h7lt'
    simpa using h7lt
  rcases lt_or_ge x 23 with h23 | h23
  · refine tier1_c 0.556 11 22 4 (by norm_num) (by norm_num) ?_
      (fun n h1 h2 => scan_use (by decide +kernel) le_rfl scan_7 n (by omega) (by omega))
      x (by exact_mod_cast h11) (by norm_num; linarith)
    simpa [mul_assoc] using leaf_sqrt11_log11_ge_four
  rcases lt_or_ge x 500 with h500 | h500
  · rcases lt_or_ge x 47 with h47 | h47
    · refine tier1_c 0.556 23 46 6 (by norm_num) (by norm_num) ?_
        (fun n h1 h2 => scan_gap6_23_46 n h1 h2)
        x (by exact_mod_cast h23) (by norm_num; linarith)
      simpa [mul_assoc] using leaf_sqrt23_log23_ge_six
    · refine tier1_c 0.556 47 499 14 (by norm_num) (by norm_num) ?_
        (fun n h1 h2 => by
          rcases lt_or_ge n 200 with hn | hn
          · exact scan_use (by decide +kernel) le_rfl scan_23 n (by omega) (by omega)
          · exact scan_gap14_200_499 n (by omega) (by omega))
        x (by exact_mod_cast h47) (by norm_num; linarith)
      simpa [mul_assoc] using leaf_sqrt47_log47_ge_fourteen
  rcases lt_or_ge x 67001 with h67001 | h67001
  · refine tier1_c 0.556 500 67000 72 (by norm_num) (by norm_num) ?_
      (fun n h1 h2 => gaps_big n (by omega) h2)
      x (by exact_mod_cast h500) (by norm_num; linarith)
    simpa [mul_assoc] using leaf_sqrt500_log500_ge_72
  · refine tier1_c 0.556 67000 3999999999999999760 1477 (by norm_num) (by norm_num) ?_
      (fun n h1 h2' => gaps_huge hG n (by omega) (by omega))
      x (by norm_num; linarith) (by norm_num; linarith)
    simpa [mul_assoc] using leaf_sqrt67000_log67000_ge_1477

end LeanLab.Dudek2014.Novelty1612
