import LeanLab.BHP1997.Rough308

namespace LeanLab.BHP1997.Task911RoughMultiplicity
open Task308
open scoped BigOperators

/-- P0069 page 32, display 4.24.
Prime eighth powers attain eight factors when the index equals the lab scale. -/
theorem initial_rough_prime_eighth_power {p : ℕ} (hp : p.Prime) :
    roughIndicator (p ^ 8) ⌈((p : ℝ) ^ 8) ^ (11 / 90 : ℝ)⌉₊ = 1 ∧
      (p ^ 8).primeFactorsList.length = 8 := by
  have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp₀ : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hcut : ⌈((p : ℝ) ^ 8) ^ (11 / 90 : ℝ)⌉₊ ≤ p := by
    apply Nat.ceil_le.mpr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp₀]
    calc
      _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
      _ = _ := Real.rpow_one _
  have hmin : (p ^ 8).minFac = p := hp.pow_minFac (by decide)
  constructor
  · rw [roughIndicator, hmin, ite_eq_left (Or.inr hcut)]
  · simp [hp.primeFactorsList_pow]

/-- P0069 pages 1, 2 and 32, display 4.24. The initial rough term attains eight prime factors
at arbitrarily large squarefree indices one half below the scale. -/
theorem exists_squarefree_initial_rough_eight_factors (N : ℕ) :
    ∃ k : ℕ,
      let x : ℝ := (k : ℝ) + 1 / 2
      N ≤ k ∧ Squarefree k ∧
        roughIndicator k ⌈x ^ (11 / 90 : ℝ)⌉₊ = 1 ∧
        k.primeFactorsList.length = 8 ∧
        ∀ θ : ℝ, 0 ≤ θ → (k : ℝ) ∈ Set.Ioc (x - 2 * x ^ θ) x := by
  classical
  let n := max N (2 ^ 396)
  have hlarge : 2 ^ 396 ≤ n := le_max_right _ _
  have hn : 0 < n := (Nat.pow_pos (by decide)).trans_le hlarge
  have hchoose (i : Fin 8) :
      ∃ p : ℕ, p.Prime ∧ 2 ^ i.val * n < p ∧ p ≤ 2 ^ (i.val + 1) * n := by
    obtain ⟨p, hp, hlow, hhigh⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ i.val * n) (by positivity)
    exact ⟨p, hp, hlow, by simpa only [pow_succ', mul_assoc] using hhigh⟩
  choose p hp hlow hhigh using hchoose
  have hstep {i j : ℕ} (hij : i ≤ j) : 2 ^ i * n ≤ 2 ^ j * n :=
    Nat.mul_le_mul_right n (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hij)
  have hmono : StrictMono p := by
    intro i j hij
    exact (hhigh i).trans_lt ((hstep (Nat.succ_le_of_lt hij)).trans_lt (hlow j))
  have hplow (i : Fin 8) : n ≤ p i := by
    have h := hstep (Nat.zero_le i.val)
    simpa only [pow_zero, one_mul] using h.trans (hlow i).le
  let k := ∏ i : Fin 8, p i
  have hklow : n ^ 8 ≤ k := by
    calc
      n ^ 8 = ∏ _ : Fin 8, n := by simp
      _ ≤ k := Finset.prod_le_prod fun i _ => hplow i
  have hkhigh : k ≤ (2 ^ 8 * n) ^ 8 := by
    calc
      k ≤ ∏ _ : Fin 8, 2 ^ 8 * n :=
        Finset.prod_le_prod fun i _ => (hhigh i).trans (hstep i.isLt)
      _ = _ := by simp
  have hn1 : 1 ≤ n := hn
  have hnk : n ≤ k := (le_self_pow₀ hn1 (by decide)).trans hklow
  have hk : k ≠ 0 := (hn.trans_le hnk).ne'
  have hperm : (List.ofFn p).Perm k.primeFactorsList :=
    Nat.primeFactorsList_unique List.prod_ofFn fun q hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact hp i
  have hdouble : 2 * k ≤ (2 ^ 9 * n) ^ 8 := calc
    _ ≤ 2 * (2 ^ 8 * n) ^ 8 := Nat.mul_le_mul_left 2 hkhigh
    _ ≤ 2 ^ 8 * (2 ^ 8 * n) ^ 8 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [← mul_pow, ← mul_assoc, ← pow_succ']
  have hpow : (2 * k) ^ 11 ≤ n ^ 90 := by
    calc
      _ ≤ ((2 ^ 9 * n) ^ 8) ^ 11 := Nat.pow_le_pow_left hdouble 11
      _ = (2 ^ 396) ^ 2 * n ^ 88 := by rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ n ^ 2 * n ^ 88 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlarge 2)
      _ = n ^ 90 := by rw [← pow_add]
  let x : ℝ := (k : ℝ) + 1 / 2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn1.trans hnk
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hxk : x ≤ ((2 * k : ℕ) : ℝ) := by
    push_cast
    dsimp [x]
    linarith
  have hcut : ⌈x ^ (11 / 90 : ℝ)⌉₊ ≤ n := by
    apply Nat.ceil_le.mpr
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx0 _)
      (Nat.cast_nonneg n) (by decide : (90 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0,
      show (11 / 90 : ℝ) * ↑(90 : ℕ) = ↑(11 : ℕ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_left₀ hx0 hxk 11).trans (by exact_mod_cast hpow)
  refine ⟨k, (le_max_left _ _).trans hnk, ?_, ?_, ?_, ?_⟩
  · exact (Nat.squarefree_iff_nodup_primeFactorsList hk).2
      (hperm.nodup_iff.mp (List.nodup_ofFn_ofInjective hmono.injective))
  · apply (rough_indicator_support _ _).2
    intro q hq hqcut hqdvd
    have hmem := (Nat.mem_primeFactorsList hk).2 ⟨hq, hqdvd⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mpr hmem)
    exact (hcut.trans (hplow i)).not_gt hqcut
  · simpa using hperm.length_eq.symm
  · intro θ hθ
    have hr : (1 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ θ := Real.one_le_rpow hx1 hθ
    exact ⟨by linarith, by linarith⟩

end LeanLab.BHP1997.Task911RoughMultiplicity
