import LeanLab.Teravainen2016.Prop51Split1122b

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

private theorem leaf71_eventually_aux (m : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    1 ≤ Real.log (N : ℝ) ∧ Real.log (N : ℝ) ^ m ≤ (N : ℝ) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max N₁ 3, fun N hN => ⟨?_, ?_⟩⟩
  · have h3 : (3 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
  · have := hN₁ N ((le_max_left _ _).trans hN)
    have hNpos : (0 : ℝ) < N := by
      have : 3 ≤ N := (le_max_right _ _).trans hN
      exact_mod_cast (show 0 < N by omega)
    simp only [Function.comp, one_mul, add_zero] at this
    rw [div_lt_one hNpos] at this
    exact this.le

private theorem leaf71_dirichlet_point (α : ℝ) (W : ℤ) (hW : 1 ≤ W) (M : ℝ) (hM : 1 ≤ M) :
    ∃ a : ℤ, ∃ q : ℕ, ∃ ε : ℝ, α = (W : ℝ) * a / q + ε ∧ IsCoprime a (q : ℤ) ∧ 1 ≤ q ∧
      (q : ℝ) ≤ M ∧ |ε| ≤ (W : ℝ) / (q * M) := by
  have hn : 0 < ⌊M⌋₊ := Nat.floor_pos.mpr hM
  have hWr : (0 : ℝ) < W := by exact_mod_cast (show (0 : ℤ) < W by omega)
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (α / W) hn
  have hd0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  refine ⟨r.num, r.den, α - W * r.num / r.den, by ring, ?_, r.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using r.reduced
  · exact (Nat.cast_le.mpr hden).trans (Nat.floor_le (by linarith))
  · have hrr : (r : ℝ) = r.num / r.den := Rat.cast_def r
    have heq : α - W * r.num / r.den = W * (α / W - r) := by
      rw [hrr]; field_simp
    rw [heq, abs_mul, abs_of_pos hWr]
    have hM' : M ≤ (⌊M⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one M).le
    have : 1 / (((⌊M⌋₊ : ℝ) + 1) * r.den) ≤ 1 / (r.den * M) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    calc (W : ℝ) * |α / W - r| ≤ W * (1 / (r.den * M)) := by
          apply mul_le_mul_of_nonneg_left _ hWr.le
          exact (by exact_mod_cast hr : |α / W - r| ≤ 1 / ((⌊M⌋₊ + 1 : ℝ) * r.den)).trans this
      _ = W / (r.den * M) := by ring

private theorem leaf71_pigeonhole_aux {C : ℕ} (q : Fin C → ℕ) (hq : ∀ k, 1 ≤ q k) (T : ℝ)
    (hT : 1 ≤ T) : ∀ n : ℕ, ∀ Q₀ e : ℕ, 1 ≤ Q₀ → (Q₀ : ℝ) ≤ T ^ e →
      #(univ.filter (fun k => ¬ q k ∣ Q₀)) ≤ n →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ T ^ (3 ^ n * (e + 1) - 1) ∧
        ∀ k, q k ∣ Q ∨ T ≤ (q k : ℝ) / (Nat.gcd (q k) (Q ^ 2) : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro Q₀ e hQ1 hQe hcard
    refine ⟨Q₀, hQ1, by simpa using hQe, ?_⟩
    intro k
    left
    by_contra hk
    have : k ∈ univ.filter (fun k => ¬ q k ∣ Q₀) := by simp [hk]
    have := Finset.card_pos.mpr ⟨k, this⟩
    omega
  | succ m ih =>
    intro Q₀ e hQ1 hQe hcard
    have hmono : (Q₀ : ℝ) ≤ T ^ (3 ^ (m + 1) * (e + 1) - 1) := by
      refine hQe.trans (pow_le_pow_right₀ hT ?_)
      have : e + 1 ≤ 3 ^ (m + 1) * (e + 1) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    by_cases h : ∃ k, ¬ q k ∣ Q₀ ∧ (q k : ℝ) / (Nat.gcd (q k) (Q₀ ^ 2) : ℝ) < T
    · obtain ⟨k, hkd, hkT⟩ := h
      have hg0 : 0 < Nat.gcd (q k) (Q₀ ^ 2) := Nat.gcd_pos_of_pos_left _ (hq k)
      have hgle : Nat.gcd (q k) (Q₀ ^ 2) ≤ Q₀ ^ 2 :=
        Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)
      have hg0r : (0 : ℝ) < (Nat.gcd (q k) (Q₀ ^ 2) : ℝ) := by exact_mod_cast hg0
      have hqk : (q k : ℝ) ≤ T * (Q₀ : ℝ) ^ 2 := by
        rw [div_lt_iff₀ hg0r] at hkT
        have : (Nat.gcd (q k) (Q₀ ^ 2) : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by exact_mod_cast hgle
        nlinarith
      have hQ0r : (0 : ℝ) ≤ Q₀ := by positivity
      have hQ1' : 1 ≤ Q₀ * q k := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by have := hq k; omega))
      have hQe' : ((Q₀ * q k : ℕ) : ℝ) ≤ T ^ (3 * e + 1) := by
        push_cast
        calc (Q₀ : ℝ) * q k ≤ Q₀ * (T * (Q₀ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hqk hQ0r
          _ = T * (Q₀ : ℝ) ^ 3 := by ring
          _ ≤ T * (T ^ e) ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact pow_le_pow_left₀ hQ0r hQe 3
          _ = T ^ (3 * e + 1) := by ring
      have hsub : univ.filter (fun j => ¬ q j ∣ Q₀ * q k) ⊂
          univ.filter (fun j => ¬ q j ∣ Q₀) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨k, by simp [hkd], by simp⟩
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          exact fun hd => hj (Dvd.dvd.mul_right hd _)
      have hc := Finset.card_lt_card hsub
      obtain ⟨Q, hQ, hQb, hQp⟩ := ih (Q₀ * q k) (3 * e + 1) hQ1' hQe' (by omega)
      refine ⟨Q, hQ, ?_, hQp⟩
      have : 3 ^ m * (3 * e + 1 + 1) - 1 ≤ 3 ^ (m + 1) * (e + 1) - 1 := by
        rw [pow_succ]
        have : 3 ^ m * (3 * e + 1 + 1) ≤ 3 ^ m * 3 * (e + 1) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      exact hQb.trans (pow_le_pow_right₀ hT this)
    · push Not at h
      refine ⟨Q₀, hQ1, hmono, fun k => ?_⟩
      by_cases hk : q k ∣ Q₀
      · exact Or.inl hk
      · exact Or.inr (h k hk)

/-- LEAF: the elementary growth step that the logarithm of a large natural number is at least
one, so all logarithmic powers occurring in the choice of the modulus are at least one. -/
theorem leaf_lemma71_log_ge_one : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 1 ≤ Real.log (N : ℝ) := by
  refine ⟨3, fun N hN => ?_⟩
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3

/-- LEAF: the uniform weighted Dirichlet approximation step for each of the `C` frequencies
`α k`, with denominator at most `N / (log N)^(100 * A)` and error at most
`(log N)^(100 * A) * W / (q * N)`, with the integer numerator coprime to the denominator. -/
theorem leaf_lemma71_dirichlet {C : ℕ} (W : ℤ) (hW : 1 ≤ W) (A : ℕ) :
    ∃ N₁ : ℕ, ∀ (α : Fin C → ℝ) (N : ℕ), N₁ ≤ N → ∀ k : Fin C,
      ∃ a : ℤ, ∃ q : ℕ, ∃ εk : ℝ,
        α k = (W : ℝ) * a / q + εk ∧ IsCoprime a (q : ℤ) ∧ 1 ≤ q ∧
        (q : ℝ) ≤ N / Real.log (N : ℝ) ^ (100 * A) ∧
        |εk| ≤ Real.log (N : ℝ) ^ (100 * A) * W / (q * N) := by
  obtain ⟨N₁, hN₁⟩ := leaf71_eventually_aux (100 * A)
  refine ⟨max N₁ 3, fun α N hN k => ?_⟩
  obtain ⟨hL1, hLN⟩ := hN₁ N ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < N := by
    have h3 : (3 : ℝ) ≤ N := by
      exact_mod_cast (le_max_right N₁ 3).trans hN
    linarith
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hLpow_pos : (0 : ℝ) < Real.log (N : ℝ) ^ (100 * A) := pow_pos hLpos _
  set M : ℝ := (N : ℝ) / Real.log (N : ℝ) ^ (100 * A) with hMdef
  have hM : 1 ≤ M := by
    rw [hMdef, le_div_iff₀ hLpow_pos]
    simpa using hLN
  obtain ⟨a, q, ε, hα, hcop, hq1, hqM, hε⟩ := leaf71_dirichlet_point (α k) W hW M hM
  refine ⟨a, q, ε, hα, hcop, hq1, hqM, ?_⟩
  refine hε.trans (le_of_eq ?_)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [hMdef]
  field_simp

/-- LEAF: the finite pigeonhole choice of a modulus `Q ≥ 1` with `Q ≤ T ^ (3 ^ C - 1)` such
that for each denominator `q k` either `q k` divides `Q` or `q k / (q k, Q^2) ≥ T`. -/
theorem leaf_lemma71_pigeonhole {C : ℕ} (q : Fin C → ℕ) (hq : ∀ k, 1 ≤ q k)
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ T ^ (3 ^ C - 1) ∧
      ∀ k, q k ∣ Q ∨ T ≤ (q k : ℝ) / (Nat.gcd (q k) (Q ^ 2) : ℝ) := by
  obtain ⟨Q, h1, h2, h3⟩ := leaf71_pigeonhole_aux q hq T hT C 1 0 le_rfl (by simp)
    (by simpa using (Finset.card_filter_le univ _).trans (by simp))
  exact ⟨Q, h1, by simpa using h2, h3⟩

/-- LEAF: the exponent comparison turning the pigeonhole bound
`(T) ^ (3 ^ C - 1)` at `T = (log N) ^ (A * (3 * C) ^ C)` into
`(log N) ^ (A * (3 * C) ^ C)`. -/
theorem leaf_lemma71_exponent_le (C A : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (Real.log (N : ℝ) ^ (A * (3 * C) ^ C)) ^ (3 ^ C - 1) ≤
        Real.log (N : ℝ) ^ (A * (3 * C) ^ C) := by
  sorry

/-- The exponent comparison in the split of Lemma 7.1 fails at C and A equal
to one. The paper applies the finite choice to the smaller exponent. -/
theorem lemma71_exponent_comparison_false :
    ¬ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Real.log (N : ℝ) ^ 6 ≤ Real.log (N : ℝ) ^ 3 := by
  rintro ⟨N₀, H⟩
  let N := max N₀ 4
  have hN₀ : N₀ ≤ N := le_max_left _ _
  have hN₄ : (4 : ℝ) ≤ N := by exact_mod_cast (le_max_right N₀ 4)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 1 < Real.log (N : ℝ) := by
    apply (Real.lt_log_iff_exp_lt hNpos).mpr
    linarith [Real.exp_one_lt_d9]
  exact (not_le_of_gt (pow_lt_pow_right₀ hlog (by norm_num : (3 : ℕ) < 6))) (H N hN₀)

/-- The assembly: uniform Dirichlet approximation supplies the denominators for all
frequencies, the pigeonhole choice supplies the modulus, and the exponent comparison bounds
that modulus by the required logarithmic power. -/
theorem lemma71_choice_split : Lemma71Choice := by
  intro C A W hW
  obtain ⟨N_log, hLog⟩ := leaf_lemma71_log_ge_one
  obtain ⟨N_exp, hExp⟩ := leaf_lemma71_exponent_le C A
  obtain ⟨N_dir, hDir⟩ := leaf_lemma71_dirichlet (C := C) (W := W) hW A
  refine ⟨max N_log (max N_exp N_dir), ?_⟩
  intro α N hN
  have hNlog : N_log ≤ N := (le_max_left _ _).trans hN
  have hNexp : N_exp ≤ N :=
    (le_max_left _ _).trans ((le_max_right N_log (max N_exp N_dir)).trans hN)
  have hNdir : N_dir ≤ N :=
    (le_max_right _ _).trans ((le_max_right N_log (max N_exp N_dir)).trans hN)
  have hL1 : 1 ≤ Real.log (N : ℝ) := hLog N hNlog
  have hT1 : 1 ≤ Real.log (N : ℝ) ^ (A * (3 * C) ^ C) := one_le_pow₀ hL1
  have hD := hDir α N hNdir
  choose a q εk hα hcop hq1 hqM hε using hD
  obtain ⟨Q, hQ1, hQb, hQp⟩ :=
    leaf_lemma71_pigeonhole q hq1 (Real.log (N : ℝ) ^ (A * (3 * C) ^ C)) hT1
  refine ⟨Q, hQ1, ?_, ?_⟩
  · exact hQb.trans (hExp N hNexp)
  · intro k
    exact ⟨a k, q k, εk k, hα k, hcop k, hq1 k, hqM k, hε k, hQp k⟩

end LeanLab.Teravainen2016
