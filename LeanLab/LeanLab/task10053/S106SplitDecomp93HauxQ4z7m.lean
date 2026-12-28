import Mathlib
import LeanLab.RieselVaughan1983.Lemma2Convergence

/-! Sharp upper bound for `H` at minus one third: the analytic core.
Private helpers for `task10053/S106SplitDecomp93Leaves.lean`.  The Euler transformation of an
alternating series is applied to `n ↦ n ^ (-s)`, with the nonnegativity of its differences.
AI wrote the Lean code. Binary Goldbach is OPEN. -/

namespace LeanLab.RieselVaughan1983.S106SplitDecomp93.HSharp
open Finset Real intervalIntegral Set
open LeanLab.RieselVaughan1983.Lemma2 (localMass mass mass_nonneg mass_zero localMass_nonneg g g_two g_four g_eight root_pow root_cube
  g_odd_prime g_odd_prime_sq g_odd_prime_cube)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedTactic false

private lemma euler_step_f7q4z7m (b : ℕ → ℝ) (L : ℝ) (hb : HasSum (fun n => (-1 : ℝ) ^ n * b n) L) : HasSum (fun n => (-1 : ℝ) ^ n * (b n - b (n + 1))) (2 * L - b 0) := by
  have h1 : HasSum (fun n => (-1 : ℝ) ^ (n + 1) * b (n + 1)) (L - b 0) := by have h := (hasSum_nat_add_iff' 1).mpr hb; simpa using h
  have h2 : HasSum (fun n => (-1 : ℝ) ^ n * b (n + 1)) (b 0 - L) := by
    have h := h1.neg
    rw [neg_sub] at h
    have heq : (fun n => -((-1 : ℝ) ^ (n + 1) * b (n + 1))) = fun n => (-1 : ℝ) ^ n * b (n + 1) := by funext n; rw [pow_succ]; ring
    rw [heq] at h
    exact h
  have h3 := hb.sub h2
  have heq : (fun n => (-1 : ℝ) ^ n * b n - (-1 : ℝ) ^ n * b (n + 1)) = fun n => (-1 : ℝ) ^ n * (b n - b (n + 1)) := by funext n; ring
  rw [heq] at h3
  have hval : L - (b 0 - L) = 2 * L - b 0 := by ring
  rwa [hval] at h3


private lemma pascal_diff_f7q4z7m (b : ℕ → ℝ) (K n : ℕ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + 1 + j)) := by
  have hbin : ∀ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j) = (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j) + (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h0 : j = 0
    · subst h0
      simp
    · have hcs : (K + 1).choose j = K.choose (j - 1) + K.choose j := by
        have h := Nat.choose_succ_succ K (j - 1)
        have hj1 : (j - 1).succ = j := by omega
        rw [hj1] at h
        exact h
      have hcast : ((K + 1).choose j : ℝ) = (K.choose j : ℝ) + (K.choose (j - 1) : ℝ) := by rw [hcs]; push_cast; ring
      rw [if_neg h0, hcast]
      ring
  have hL : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j)) = (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) + (∑ j ∈ Finset.range (K + 2), (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j))) := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hbin
  have hA : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) = ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j) := by
    rw [Finset.sum_range_succ]
    have hz : (K.choose (K + 1) : ℝ) = 0 := by rw [Nat.cast_eq_zero]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]
    ring
  have hB : (∑ j ∈ Finset.range (K + 2), (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j))) = - (∑ i ∈ Finset.range (K + 1), (-1 : ℝ) ^ i * (K.choose i : ℝ) * b (n + 1 + i)) := by
    rw [Finset.sum_range_succ']
    have hf0 : (if (0 : ℕ) = 0 then (0 : ℝ) else (-1 : ℝ) ^ (0 : ℕ) * (K.choose (0 - 1) : ℝ) * b (n + 0)) = 0 := by simp
    rw [hf0, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_neg (Nat.succ_ne_zero i)]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    have hpw : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by rw [pow_succ]; ring
    rw [hpw]
    ring
  rw [hL, hA, hB]
  ring

private lemma summable_D_f7q4z7m (b : ℕ → ℝ) (hb : Summable b) : ∀ k : ℕ, Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) := by
  intro k
  induction k with
  | zero =>
    simpa using hb
  | succ k ih =>
    have hshift : Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + 1 + j)) := by have h := (summable_nat_add_iff (f := fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) 1).mpr ih; exact h.congr (fun n => by simp [add_assoc])
    exact (ih.sub hshift).congr (fun n => (pascal_diff_f7q4z7m b k n).symm)


private lemma euler_identity_f7q4z7m (b : ℕ → ℝ) (hb : Summable b) : ∀ K : ℕ, (∑' n : ℕ, (-1 : ℝ) ^ n * b n) = (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (0 + j))) + (1 / (2 : ℝ) ^ K) * (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set D : ℕ → ℕ → ℝ := fun k n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j) with hD
    have hsumD : Summable (D K) := summable_D_f7q4z7m b hb K
    have hT : HasSum (fun n => (-1 : ℝ) ^ n * D K n) (∑' n, (-1 : ℝ) ^ n * D K n) :=
      hsumD.alternating.hasSum
    have hstep := euler_step_f7q4z7m (D K) (∑' n, (-1 : ℝ) ^ n * D K n) hT
    have hrec : ∀ n, D K n - D K (n + 1) = D (K + 1) n := by intro n; exact (pascal_diff_f7q4z7m b K n).symm
    have hfun : (fun n => (-1 : ℝ) ^ n * (D K n - D K (n + 1))) = fun n => (-1 : ℝ) ^ n * D (K + 1) n := by funext n; rw [hrec n]
    rw [hfun] at hstep
    have htsum : (∑' n, (-1 : ℝ) ^ n * D (K + 1) n) = 2 * (∑' n, (-1 : ℝ) ^ n * D K n) - D K 0 :=
      hstep.tsum_eq
    change (∑' n : ℕ, (-1 : ℝ) ^ n * b n) =
      (∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) * D k 0) +
        (1 / (2 : ℝ) ^ (K + 1)) * (∑' n : ℕ, (-1 : ℝ) ^ n * D (K + 1) n)
    rw [ih, htsum, Finset.sum_range_succ]
    rw [show (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K from pow_succ' 2 K]
    have h2K : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    field_simp
    ring


private lemma alt_bound_f7q4z7m (c : ℕ → ℝ) (hanti : Antitone c) (hsum : Summable c) : |∑' n : ℕ, (-1 : ℝ) ^ n * c n| ≤ c 0 := by have h := alternating_series_error_bound c hanti hsum 0; simpa using h

private lemma fd_pascal_f7q4z7m (h : ℝ → ℝ) (K : ℕ) (x : ℝ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (x + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + 1 + j)) := by have := pascal_diff_f7q4z7m (fun n : ℕ => h (x + n)) K 0; simpa [Nat.cast_zero, zero_add, add_assoc] using this

/-- Transplanted from the target file (first pass, tag q4z7m): the primes below 252 as a list and the
    gcd-with-primorial primality test below 65536. -/
private lemma prime_dvd_list_prod_le_f7q4z7m {q B : ℕ} (hq : q.Prime) : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a ∧ a ≤ B) → q ∣ l.prod → q ≤ B := by
  intro l
  induction l with
  | nil => intro _ hd; have h1 := Nat.dvd_one.mp hd; have h2 := hq.two_le; omega
  | cons a t ih =>
    intro hle hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have ha := hle a (by simp)
      exact le_trans (Nat.le_of_dvd ha.1 h) ha.2
    · exact ih (fun b hb => hle b (by simp [hb])) h

private lemma D251_eq_q4z7m : (List.range 252).filter (fun n => decide (Nat.Prime n)) =
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) := by decide +kernel

private lemma D251_nodup_q4z7m : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ).Nodup := by decide +kernel
private lemma D251_primes_q4z7m : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ), Nat.Prime p := by
  intro p hp
  have hmem : p ∈ (List.range 252).filter (fun m => decide (Nat.Prime m)) := by
    rw [D251_eq_q4z7m]; exact hp
  simpa using (List.mem_filter.mp hmem).2

private lemma D251_le_q4z7m : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ), p ≤ 251 := by
  intro p hp
  have hmem : p ∈ (List.range 252).filter (fun m => decide (Nat.Prime m)) := by
    rw [D251_eq_q4z7m]; exact hp
  have := List.mem_range.mp (List.mem_filter.mp hmem).1
  omega

private lemma D251_pos_q4z7m : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ), 0 < p := by
  intro p hp; exact (D251_primes_q4z7m p hp).pos

private lemma mem_D251_of_prime_q4z7m (n : ℕ) (hn : n ≤ 251) (hp : Nat.Prime n) :
    n ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) := by
  have hmem : n ∈ (List.range 252).filter (fun m => decide (Nat.Prime m)) := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simpa using hp⟩
  rwa [D251_eq_q4z7m] at hmem

private lemma M251_eq_q4z7m : (64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 : ℕ) = ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ).prod := by decide +kernel

private lemma prime_iff_gcd_large_251_q4z7m (n : ℕ) (hn1 : 251 < n) (hn2 : n ≤ 65536) :
    Nat.Prime n ↔ Nat.gcd n (64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 : ℕ) = 1 := by
  constructor
  · intro hp
    by_contra hg
    have hpos : 0 < Nat.gcd n (64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 : ℕ) := Nat.gcd_pos_of_pos_right n (by norm_num)
    have hg1 : Nat.gcd n (64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 : ℕ) ≠ 1 := hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg1
    have hqn : q ∣ n := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqM : q ∣ (64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 : ℕ) := hqd.trans (Nat.gcd_dvd_right _ _)
    have hq251 : q ≤ 251 := by
      rw [M251_eq_q4z7m] at hqM
      exact prime_dvd_list_prod_le_f7q4z7m (B := 251) hq _ (fun a ha => ⟨D251_pos_q4z7m a ha, D251_le_q4z7m a ha⟩) hqM
    have hqeq : q = n := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqn
    omega
  · intro hg
    by_contra hnp
    have hpos : 0 < n := by omega
    have hmin : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hdv : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hpos hnp
    have hle255 : n.minFac ≤ 255 := by
      by_contra h
      have hs1 : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.2 hsq
      have hs2 : Nat.sqrt n ≤ Nat.sqrt 65536 := Nat.sqrt_le_sqrt hn2
      have hs3 : Nat.sqrt 65536 < 257 := Nat.sqrt_lt'.2 (by norm_num)
      have heq : n.minFac = 256 := by omega
      rw [heq] at hmin
      norm_num at hmin
    have hle251 : n.minFac ≤ 251 := by
      by_contra h
      have h1 : 252 ≤ n.minFac := by omega
      have h2 : n.minFac ≤ 255 := by linarith
      have h3 : n.minFac = 252 ∨ n.minFac = 253 ∨ n.minFac = 254 ∨ n.minFac = 255 := by omega
      rcases h3 with h3 | h3 | h3 | h3 <;> rw [h3] at hmin <;> norm_num at hmin
    have hminD : n.minFac ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) := mem_D251_of_prime_q4z7m n.minFac hle251 hmin
    have hmindvd : n.minFac ∣ (64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 : ℕ) := by rw [M251_eq_q4z7m]; exact List.dvd_prod hminD
    have hgd : n.minFac ∣ Nat.gcd n (64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 : ℕ) := Nat.dvd_gcd hdv hmindvd
    rw [hg] at hgd
    have hle1 := Nat.le_of_dvd (by norm_num) hgd
    have h2 := hmin.two_le
    omega


private lemma atanh_bounds_f7q4z7m (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1 / 3) (K : ℕ) : (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) ≤ Real.log (1 + z) - Real.log (1 - z) ∧ Real.log (1 + z) - Real.log (1 - z) ≤ (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) + 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := by
  have hz1 : |z| < 1 := by rw [abs_of_nonneg hz]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hz1
  have hl := sum_le_hasSum (Finset.range K) (fun k _ => by positivity) hs
  refine ⟨hl, ?_⟩
  rw [← hasSum_nat_add_iff' K] at hs
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z)
    (show z ^ 2 < 1 by nlinarith)).mul_left (2 * z ^ (2 * K + 1))
  have hu := hasSum_le
    (f := fun k => (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * z ^ (2 * (k + K) + 1))
    (g := fun k => 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k)
    (fun k => by
      have hp : z ^ (2 * (k + K) + 1) = z ^ (2 * K + 1) * (z ^ 2) ^ k := by rw [← pow_mul, ← pow_add]; congr 1; omega
      have hk : (1 : ℝ) / (2 * ((k + K : ℕ) : ℝ) + 1) ≤ 1 := by
        have h0 : (0 : ℝ) ≤ ((k + K : ℕ) : ℝ) := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < 2 * ((k + K : ℕ) : ℝ) + 1 := by linarith
        have h1 : (1 : ℝ) ≤ 2 * ((k + K : ℕ) : ℝ) + 1 := by linarith
        exact (div_le_one hpos).mpr h1
      have hnon : 0 ≤ 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz _)) (pow_nonneg (sq_nonneg z) k)
      rw [hp]
      calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (z ^ (2 * K + 1) * (z ^ 2) ^ k)
          = (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (2 * z ^ (2 * K + 1) * (z ^ 2) ^ k) := by ring
        _ ≤ 1 * (2 * z ^ (2 * K + 1) * (z ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_right hk hnon
        _ = 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k := by ring) hs hg
  have hgeom : ∑' k : ℕ, 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k = 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := hg.tsum_eq
  linarith

private lemma log_two_bounds16_f7q4z7m : (((6931471805599453 / 10 ^ 16 : ℚ)) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (((6931471805599454 / 10 ^ 16 : ℚ)) : ℝ) := by
  have h := atanh_bounds_f7q4z7m (1 / 3) (by norm_num) (by norm_num) 18
  have he : Real.log (1 + 1 / 3) - Real.log (1 - 1 / 3) = Real.log 2 := by rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [he] at h
  have hQlo : ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) ≤ ∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1) := by norm_num [Finset.sum_range_succ]
  have hQhi : (∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1)) + 2 * (1 / 3 : ℝ) ^ (2 * 18 + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ ≤ ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) := by norm_num [Finset.sum_range_succ]
  constructor
  · linarith [h.1, hQlo]
  · linarith [h.2, hQhi]


/-- The derivative of one shifted power `x ↦ x ^ (-s)`. -/
private lemma pow_deriv_q4z7m (s : ℝ) (c : ℕ) (x : ℝ) (hx : 0 < x + (c : ℝ)) :
    HasDerivAt (fun y : ℝ => (y + (c : ℝ)) ^ (-s)) ((-s) * (x + (c : ℝ)) ^ (-(s + 1))) x := by
  have h : HasDerivAt (fun z : ℝ => z ^ (-s)) ((-s) * (x + (c : ℝ)) ^ (-s - 1)) (x + (c : ℝ)) :=
    Real.hasDerivAt_rpow_const (Or.inl (by linarith : x + (c : ℝ) ≠ 0))
  have h2 := h.comp_add_const x (c : ℝ)
  convert h2 using 1
  ring

/-- The `k`-th alternating binomial sum of `x ↦ x ^ (-s)` is differentiable. -/
private lemma Df_deriv_q4z7m (s : ℝ) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
        (y + ((j + 1 : ℕ) : ℝ)) ^ (-s))
      (∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) * ((-s) *
        (x + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1)))) x := by
  refine HasDerivAt.fun_sum (u := Finset.range (k + 1))
    (A := fun j y => ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) * (y + ((j + 1 : ℕ) : ℝ)) ^ (-s))
    (A' := fun j => ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) * ((-s) *
      (x + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1)))) (fun j _ => ?_)
  have hc : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos j)
  exact (pow_deriv_q4z7m s (j + 1) x (by linarith)).const_mul _

/-- Pascal's rule for the alternating binomial sums of `x ↦ x ^ (-s)`. -/
private lemma Df_step_q4z7m (s : ℝ) (k : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j * (((k + 1).choose j : ℕ) : ℝ) *
        (x + ((j + 1 : ℕ) : ℝ)) ^ (-s)) =
      (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ) *
        (x + ((j + 1 : ℕ) : ℝ)) ^ (-s)) -
      (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ) *
        (x + 1 + ((j + 1 : ℕ) : ℝ)) ^ (-s)) := by
  have key : ∀ (K : ℕ) (c : ℝ), (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (c + ((j + 1 : ℕ) : ℝ)) ^ (-s)) = ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      ((c + (j : ℝ)) + 1) ^ (-s) := by
    intro K c
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [key (k + 1) x, key k x, key k (x + 1)]
  exact fd_pascal_f7q4z7m (fun t : ℝ => (t + 1) ^ (-s)) k x

/-- The alternating binomial sums of `x ↦ x ^ (-s)` are nonnegative for `x ≥ 1`. -/
private lemma Df_nonneg_q4z7m : ∀ (k : ℕ) (s : ℝ), 0 < s → ∀ x : ℝ, 0 ≤ x →
    0 ≤ ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ) * (x + ((j + 1 : ℕ) : ℝ)) ^ (-s) := by
  intro k
  induction k with
  | zero =>
    intro s _ x hx
    have h1 : 0 ≤ (x + (1 : ℝ)) ^ (-s) := Real.rpow_nonneg (by linarith) _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, one_mul, Finset.sum_singleton]
    simpa using h1
  | succ k ih =>
    intro s hs x hx
    have hderiv : ∀ y ∈ Set.Ioo x (x + 1),
        HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
          (y + ((j + 1 : ℕ) : ℝ)) ^ (-s))
        ((-s) * ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
          (y + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1))) y := by
      intro y hY
      have h0 := Df_deriv_q4z7m s k y (by
        have := Set.mem_Ioo.mp hY
        linarith)
      convert h0 using 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hderiv2 : ∀ y ∈ Set.Icc x (x + 1),
        HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
          (y + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1)))
        (-(s + 1) * ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
          (y + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1 + 1))) y := by
      intro y hY
      have h0 := Df_deriv_q4z7m (s + 1) k y (by
        have := Set.mem_Icc.mp hY
        linarith)
      convert h0 using 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hcont1 : ContinuousOn (fun y : ℝ => ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
        (y + ((j + 1 : ℕ) : ℝ)) ^ (-s)) (Set.Icc x (x + 1)) :=
      fun y hy => (Df_deriv_q4z7m s k y (by
        have := Set.mem_Icc.mp hy
        linarith)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn (fun y : ℝ => (-s) * ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) * (y + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1))) (Set.Icc x (x + 1)) :=
      continuousOn_const.mul (fun y hy => (Df_deriv_q4z7m (s + 1) k y (by
        have := Set.mem_Icc.mp hy
        linarith)).continuousAt.continuousWithinAt)
    have hint : IntervalIntegrable (fun y : ℝ => (-s) * ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) * (y + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1))) MeasureTheory.volume x (x + 1) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith) hcont2
    have hftc : ∫ y in x..(x + 1), ((-s) * ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) * (y + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1))) =
        (∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
          ((x + 1) + ((j + 1 : ℕ) : ℝ)) ^ (-s)) -
        (∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
          (x + ((j + 1 : ℕ) : ℝ)) ^ (-s)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont1 hderiv hint
    have hint2 : 0 ≤ ∫ y in x..(x + 1), (∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ)) *
        (y + ((j + 1 : ℕ) : ℝ)) ^ (-(s + 1))) := by
      refine intervalIntegral.integral_nonneg (by linarith) (fun y hy => ?_)
      exact ih (s + 1) (by linarith) y (by
        have := Set.mem_Icc.mp hy
        linarith)
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [Df_step_q4z7m s k x]
    have hs0 : 0 ≤ s := le_of_lt hs
    nlinarith [mul_nonneg hs0 hint2]

/-- At natural arguments the alternating binomial sums are antitone. -/
private lemma D_nat_anti_q4z7m (s : ℝ) (hs : 0 < s) (K : ℕ) :
    Antitone (fun n : ℕ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      ((n + j + 1 : ℕ) : ℝ) ^ (-s)) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have hstep := pascal_diff_f7q4z7m (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-s)) K n
  have hnn : 0 ≤ ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * (((K + 1).choose j : ℕ) : ℝ) *
      ((n + j + 1 : ℕ) : ℝ) ^ (-s) := by
    have h := Df_nonneg_q4z7m (K + 1) s hs (n : ℝ) (by exact_mod_cast Nat.zero_le n)
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  linarith [hstep, hnn]

/-- Euler's transformation: the alternating series `Σ (-1)ⁿ (n+1)⁻ˢ` is at most its first
`K + 1` Euler terms plus `2 ^ (-K)` times the `K`-th difference at zero. -/
private lemma eta_le_q4z7m (s : ℝ) (hs : 1 < s) (K : ℕ) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s))) ≤
      (∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-s)))) +
      (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
        (((j + 1 : ℕ) : ℝ) ^ (-s))) := by
  have hb : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
    have h : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
      rw [Real.summable_nat_rpow]
      linarith
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s)) 1).mpr h
    exact h1.congr (fun n => by push_cast; ring)
  have hid := euler_identity_f7q4z7m (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s)) hb K
  have hsumD : Summable (fun n : ℕ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((n + j + 1 : ℕ) : ℝ) ^ (-s))) :=
    summable_D_f7q4z7m (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s)) hb K
  have hanti : Antitone (fun n : ℕ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((n + j + 1 : ℕ) : ℝ) ^ (-s))) := by
    have h := D_nat_anti_q4z7m s (by linarith) K
    refine fun a b hab => ?_
    have hab' := h hab
    convert hab' using 1
  have hto : (∑' n : ℕ, (-1 : ℝ) ^ n * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((n + j + 1 : ℕ) : ℝ) ^ (-s)))) ≤
      (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-s))) := by
    have h := alt_bound_f7q4z7m (fun n : ℕ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((n + j + 1 : ℕ) : ℝ) ^ (-s))) hanti hsumD
    simpa only [Nat.zero_add] using (abs_le.mp h).2
  rw [hid]
  simp only [Nat.zero_add]
  have hmul : (1 / (2 : ℝ) ^ K) * (∑' n : ℕ, (-1 : ℝ) ^ n * (∑ j ∈ Finset.range (K + 1),
      (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) * (((n + j + 1 : ℕ) : ℝ) ^ (-s)))) ≤
      (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
        (((j + 1 : ℕ) : ℝ) ^ (-s))) := mul_le_mul_of_nonneg_left hto (by positivity)
  rw [Finset.sum_range_succ]
  have hK0 : 0 ≤ ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((j + 1 : ℕ) : ℝ) ^ (-s)) := by simpa using Df_nonneg_q4z7m K s (by linarith) 0 (by norm_num)
  have h2 : (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((j + 1 : ℕ) : ℝ) ^ (-s))) ≤ (1 / (2 : ℝ) ^ (K + 1)) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((j + 1 : ℕ) : ℝ) ^ (-s))) + (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
      (((j + 1 : ℕ) : ℝ) ^ (-s))) := by
    calc (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
          (((j + 1 : ℕ) : ℝ) ^ (-s))) ≤ (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
          (((j + 1 : ℕ) : ℝ) ^ (-s))) + (1 / (2 : ℝ) ^ (K + 1)) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
          (((j + 1 : ℕ) : ℝ) ^ (-s))) := le_add_of_nonneg_right (mul_nonneg (by positivity) hK0)
      _ = (1 / (2 : ℝ) ^ (K + 1)) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
          (((j + 1 : ℕ) : ℝ) ^ (-s))) + (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) *
          (((j + 1 : ℕ) : ℝ) ^ (-s))) := add_comm _ _
  linarith [hmul, h2]


/-- The alternating series of `s`-th powers against the full series, in real form. -/
private lemma eta_eq_q4z7m (s : ℝ) (hs : 1 < s) :
    (1 - 2 ^ (1 - s)) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s)) := by
  have hT : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
    have h : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by rw [Real.summable_nat_rpow]; linarith
    exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s)) 1).mpr h).congr (fun n => by push_cast; ring)
  have hTe : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-s)) := hT.comp_injective (by intro a b h; omega)
  have hTo : Summable (fun k : ℕ => ((2 * k + 1 + 1 : ℕ) : ℝ) ^ (-s)) :=
    hT.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)
  have heta : Summable (fun n : ℕ => (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s))) := hT.alternating
  have hE : (∑' k : ℕ, ((2 * k + 1 + 1 : ℕ) : ℝ) ^ (-s)) = 2 ^ (-s) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hc : ((2 * k + 1 + 1 : ℕ) : ℝ) = (2 : ℝ) * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hc, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s)))
    (heta.comp_injective (by intro a b h; omega)) (heta.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega))
  have hsplitT := tsum_even_add_odd (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s)) hTe hTo
  have h2k : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k => by rw [pow_mul]; norm_num
  have h2k1 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    intro k
    rw [pow_add, h2k]
    norm_num
  simp only [h2k, h2k1, one_mul, neg_one_mul] at hsplit
  have h1 : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ^ (-s)) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) - ∑' k : ℕ, ((2 * k + 1 + 1 : ℕ) : ℝ) ^ (-s) := by
    linarith [hsplitT]
  have hpow : (2 : ℝ) ^ (1 - s) = 2 * (2 : ℝ) ^ (-s) := by
    rw [show (1 - s : ℝ) = 1 + (-s) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [tsum_neg] at hsplit
  rw [h1, hE] at hsplit
  have hgoal : (1 - 2 ^ (1 - s)) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) - 2 ^ (-s) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) -
        2 ^ (-s) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) := by rw [hpow]; ring
  rw [hgoal]
  linarith [hsplit]


/-- `p⁻ˢ < 1` for `p ≥ 2`. -/
private lemma hlt_of_q4z7m (s : ℝ) (hs : 0 < s) {p : ℕ} (hp : 1 < p) : (p : ℝ) ^ (-s) < 1 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

/-- `(p⁻¹)^s = p⁻ˢ`, the value of the multiplicative function at `p ≥ 1`. -/
private lemma inv_pow_eq_q4z7m (s : ℝ) {p : ℕ} (hp : 1 ≤ p) : ((p : ℝ)⁻¹) ^ s = (p : ℝ) ^ (-s) :=
  (Real.rpow_neg_eq_inv_rpow (p : ℝ) s).symm

/-- The logarithm of the full series of `s`-th powers, as a sum over the primes. -/
private lemma hasSum_log_q4z7m (s : ℝ) (hs : 1 < s) :
    HasSum (fun n : ℕ => (if n.Prime then - Real.log (1 - (n : ℝ) ^ (-s)) else 0))
      (Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ s)) := by
  have hs0 : s ≠ 0 := by linarith
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n : ℝ)⁻¹) ^ s
      map_zero' := by simp [Real.zero_rpow hs0]
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [Nat.cast_mul, mul_inv_rev]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        exact mul_comm _ _}
  have hfv : ∀ n, f n = (if n = 0 then 0 else (n : ℝ) ^ (-s)) := by
    intro n
    by_cases h : n = 0
    · simp [h, f, Real.zero_rpow hs0]
    · simp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, if_neg h]
      exact inv_pow_eq_q4z7m s (by omega)
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := Real.summable_nat_rpow.mpr (by linarith)
  have hnorm : Summable (fun n => ‖f n‖) := by
    refine hg.congr (fun n => ?_)
    rw [hfv n]
    by_cases h : n = 0
    · simp [h, Real.zero_rpow (show -s ≠ 0 by linarith)]
    · rw [if_neg h]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le n : (0 : ℕ) ≤ n)) _)]
  have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f) hnorm
  have hlt : ∀ p : ℕ, 1 < p → (p : ℝ) ^ (-s) < 1 := by
    intro p hp
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hfp : ∀ p : Nat.Primes, f p = (p : ℝ) ^ (-s) ∧ (p : ℝ) ^ (-s) < 1 := by
    intro p
    refine ⟨?_, hlt p p.2.one_lt⟩
    rw [hfv (p : ℕ), if_neg (p.2.ne_zero)]
  have hq : ∀ p : Nat.Primes, 0 < (1 - f p)⁻¹ := by
    intro p
    have h1 := (hfp p).2
    rw [← (hfp p).1] at h1
    have : (0 : ℝ) < 1 - f p := by linarith
    exact inv_pos.2 this
  have hlogs : Summable (fun p : Nat.Primes => Real.log ((1 - f p)⁻¹)) := by
    have hle : ∀ p : Nat.Primes, Real.log ((1 - f p)⁻¹) ≤ 2 * f p := by
      intro p
      have h1 := (hfp p).2
      rw [← (hfp p).1] at h1
      have h0 : (0 : ℝ) < 1 - f p := by linarith
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
      have hval : (1 - f p)⁻¹ - 1 = f p * (1 / (1 - f p)) := by field_simp; ring
      rw [hval] at hlog
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (Nat.Prime.two_le p.2)
      have hhalf : f p ≤ 1 / 2 := by
        rw [(hfp p).1, Real.rpow_neg_eq_inv_rpow]
        calc ((p : ℝ)⁻¹) ^ s ≤ ((2 : ℝ)⁻¹) ^ s :=
              Real.rpow_le_rpow (inv_nonneg.2 (Nat.cast_nonneg _)) (by
                have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.Prime.pos p.2)
                simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2) (by linarith)
          _ = (2 : ℝ) ^ (-s) := (Real.rpow_neg_eq_inv_rpow 2 s).symm
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
          _ = 1 / 2 := by norm_num
      have hden : 1 / (1 - f p) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc Real.log ((1 - f p)⁻¹) ≤ f p * (1 / (1 - f p)) := hlog
        _ ≤ f p * 2 := mul_le_mul_of_nonneg_left hden (by
          rw [(hfp p).1]; exact Real.rpow_nonneg (by positivity) _)
        _ = 2 * f p := by ring
    have hsub : Summable (fun p : Nat.Primes => f p) := by
      refine Summable.subtype (hnorm.congr (fun n => ?_)) Nat.Prime
      rw [Real.norm_eq_abs]
      exact abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) s)
    have hnn : ∀ p : Nat.Primes, 0 ≤ Real.log ((1 - f p)⁻¹) := by
      intro p
      have h1 := (hfp p).2
      rw [← (hfp p).1] at h1
      have hz : (0 : ℝ) < 1 - f p := by linarith
      have hf0 : (0 : ℝ) ≤ f p := by rw [(hfp p).1]; exact Real.rpow_nonneg (by positivity) _
      have hle2 : 1 - f p ≤ 1 := by linarith
      have hc : (1 : ℝ) ≤ (1 - f p)⁻¹ := one_le_inv_iff₀.mpr ⟨hz, hle2⟩
      exact Real.log_nonneg hc
    exact Summable.of_nonneg_of_le hnn hle (hsub.mul_left 2)
  have hexp := Real.rexp_tsum_eq_tprod (f := fun p : Nat.Primes => (1 - f p)⁻¹) hq hlogs
  change HasSum (fun n : ℕ => (if n.Prime then - Real.log (1 - (n : ℝ) ^ (-s)) else 0))
    (Real.log (∑' n : ℕ, f n))
  rw [← hprod.tprod_eq, ← hexp, Real.log_exp]
  have hlog : ∀ p : Nat.Primes, Real.log ((1 - f p)⁻¹) = - Real.log (1 - (p : ℝ) ^ (-s)) := by
    intro p
    have : f p = (p : ℝ) ^ (-s) := (hfp p).1
    rw [Real.log_inv, this]
  have hH : HasSum (fun p : Nat.Primes => - Real.log (1 - (p : ℝ) ^ (-s))) (∑' p : Nat.Primes, Real.log ((1 - f p)⁻¹)) :=
    HasSum.congr_fun hlogs.hasSum (fun p => (hlog p).symm)
  have hHas := (hasSum_subtype_iff_indicator (f := fun n : ℕ => - Real.log (1 - ((n : ℕ) : ℝ) ^ (-s)))
    (s := {n : ℕ | Nat.Prime n})).mp hH
  refine HasSum.congr_fun hHas (fun n => ?_)
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

/-- The primes above `N`: their `s`-th powers are at most the log of the full series minus
the logarithm terms of the primes below `N`. -/
private lemma tail_le_q4z7m (s : ℝ) (hs : 1 < s) (N : ℕ) :
    (∑' k : ℕ, (if (k + N).Prime then ((k + N : ℕ) : ℝ) ^ (-s) else 0)) ≤
      Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ s) -
        (∑ n ∈ Finset.range N, (if n.Prime then - Real.log (1 - (n : ℝ) ^ (-s)) else 0)) := by
  have hG := hasSum_log_q4z7m s hs
  have hsplit := hG.summable.sum_add_tsum_nat_add N
  have hterm : ∀ k : ℕ, (if (k + N).Prime then ((k + N : ℕ) : ℝ) ^ (-s) else 0) ≤
      (if (k + N).Prime then - Real.log (1 - ((k + N : ℕ) : ℝ) ^ (-s)) else 0) := by
    intro k
    by_cases h : (k + N).Prime
    · rw [if_pos h, if_pos h]
      have h1 : ((k + N : ℕ) : ℝ) ^ (-s) < 1 := hlt_of_q4z7m s (by linarith) h.one_lt
      have hpos : (0 : ℝ) < 1 - ((k + N : ℕ) : ℝ) ^ (-s) := by linarith
      have hl := Real.log_le_sub_one_of_pos hpos
      have : 1 - ((k + N : ℕ) : ℝ) ^ (-s) - 1 = -((k + N : ℕ) : ℝ) ^ (-s) := by ring
      rw [this] at hl
      linarith
    · rw [if_neg h, if_neg h]
  have hf : Summable (fun k : ℕ => (if (k + N).Prime then ((k + N : ℕ) : ℝ) ^ (-s) else 0)) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [positivity; exact le_rfl])
      hterm
      ((summable_nat_add_iff (f := fun n : ℕ => (if n.Prime then - Real.log (1 - (n : ℝ) ^ (-s)) else 0)) N).mpr hG.summable)
  have hle : (∑' k : ℕ, (if (k + N).Prime then ((k + N : ℕ) : ℝ) ^ (-s) else 0)) ≤
      ∑' k : ℕ, (if (k + N).Prime then - Real.log (1 - ((k + N : ℕ) : ℝ) ^ (-s)) else 0) :=
    Summable.tsum_le_tsum hterm hf
      ((summable_nat_add_iff (f := fun n : ℕ => (if n.Prime then - Real.log (1 - (n : ℝ) ^ (-s)) else 0)) N).mpr hG.summable)
  have ht : Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ s) =
      (∑ n ∈ Finset.range N, (if n.Prime then - Real.log (1 - (n : ℝ) ^ (-s)) else 0)) +
      ∑' k : ℕ, (fun n : ℕ => (if n.Prime then - Real.log (1 - (n : ℝ) ^ (-s)) else 0)) (k + N) := by
    dsimp only
    rw [← hG.tsum_eq]
    exact hsplit.symm
  linarith

/-- The cube of the scaled cube root, as an identity over the naturals. -/
private lemma cube_of_scaled_root_q4z7m (p K : ℕ) :
    ((10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = p * (10 : ℝ) ^ (3 * K) := by
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg p), ← pow_mul]
  have h1 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
  have h2 : (K : ℕ) * 3 = 3 * K := by ring
  rw [h1, Real.rpow_one, h2]
  push_cast
  ring

/-- One integer Newton step towards the cube root of `P`, taken from above, stays above it. -/
private lemma newton_step_cube_q4z7m (x P : ℕ) (hx : P ≤ x ^ 3) :
    P ≤ (x - (x ^ 3 - P) / (3 * x ^ 2)) ^ 3 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using hx
  have hxpos : 0 < x := by omega
  have hqle : (x ^ 3 - P) / (3 * x ^ 2) ≤ x := by
    have h2 : 3 * x ^ 2 * ((x ^ 3 - P) / (3 * x ^ 2)) ≤ x ^ 3 - P := Nat.mul_div_le (x ^ 3 - P) (3 * x ^ 2)
    have h3 : x ^ 3 - P ≤ 3 * x ^ 3 :=
      le_trans (Nat.sub_le (x ^ 3) P) (le_of_eq (show x ^ 3 = 1 * x ^ 3 by ring) |>.trans (mul_le_mul_of_nonneg_right (by omega) (Nat.zero_le (x ^ 3))))
    have h4 : 3 * x ^ 2 * x = 3 * x ^ 3 := by ring
    have h5 : 3 * x ^ 2 * ((x ^ 3 - P) / (3 * x ^ 2)) ≤ 3 * x ^ 2 * x :=
      calc 3 * x ^ 2 * ((x ^ 3 - P) / (3 * x ^ 2)) ≤ x ^ 3 - P := h2
        _ ≤ 3 * x ^ 3 := h3
        _ = 3 * x ^ 2 * x := h4.symm
    exact Nat.le_of_mul_le_mul_left h5 (by positivity)
  have hq3 : (x ^ 3 - P) / (3 * x ^ 2) ≤ 3 * x := le_trans hqle (by omega)
  have hmul : 3 * x ^ 2 * ((x ^ 3 - P) / (3 * x ^ 2)) ≤ x ^ 3 - P := Nat.mul_div_le (x ^ 3 - P) (3 * x ^ 2)
  have key : (P : ℤ) ≤ ((x - (x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) ^ 3 := by
    have hc : ((x - (x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) = (x : ℤ) - ((x ^ 3 - P) / (3 * x ^ 2) : ℕ) := Nat.cast_sub hqle
    have hm : (3 : ℤ) * (x : ℤ) ^ 2 * ((x ^ 3 - P) / (3 * x ^ 2) : ℕ) ≤ (x : ℤ) ^ 3 - P := by
      exact_mod_cast hmul
    have h1 : 0 ≤ ((3 * x - (x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) := Nat.cast_nonneg _
    have hq0 : 0 ≤ (((x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) := Nat.cast_nonneg _
    have hnn : 0 ≤ (((x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) * (((x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) *
        ((3 * x - (x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) := mul_nonneg (mul_nonneg hq0 hq0) h1
    calc (P : ℤ) = (x : ℤ) ^ 3 - ((x : ℤ) ^ 3 - P) := by ring
      _ ≤ (x : ℤ) ^ 3 - (3 * (x : ℤ) ^ 2 * ((x ^ 3 - P) / (3 * x ^ 2) : ℕ)) := by linarith
      _ ≤ (x : ℤ) ^ 3 - (3 * (x : ℤ) ^ 2 * ((x ^ 3 - P) / (3 * x ^ 2) : ℕ)) +
            (((x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) * (((x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) *
              ((3 * x - (x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ) := by linarith
      _ = (((x - (x ^ 3 - P) / (3 * x ^ 2) : ℕ) : ℤ)) ^ 3 := by
        rw [hc, Nat.cast_sub hq3]; push_cast; ring
  rw [← Nat.cast_pow] at key
  exact_mod_cast key

/-- The integer Newton iteration, from a start above the root, over a list. -/
private lemma newton_fold_cube_q4z7m (P : ℕ) (l : List ℕ) :
    ∀ x0 : ℕ, P ≤ x0 ^ 3 → P ≤ (l.foldl (fun x _ => x - (x ^ 3 - P) / (3 * x ^ 2)) x0) ^ 3 := by
  induction l with
  | nil => intro x0 h0; simpa using h0
  | cons a t ih =>
    intro x0 h0
    simp only [List.foldl_cons]
    exact ih _ (newton_step_cube_q4z7m x0 P h0)

/-- The start value of the iteration is above the cube root. -/
private lemma newton_start_cube_q4z7m (P : ℕ) (hP : 0 < P) :
    P ≤ (2 ^ (Nat.log 2 P / 3 + 1)) ^ 3 := by
  have h1 : P < 2 ^ (Nat.log 2 P).succ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) P
  have h2 : Nat.log 2 P + 1 ≤ 3 * (Nat.log 2 P / 3 + 1) := by omega
  calc P ≤ 2 ^ (Nat.log 2 P + 1) := le_of_lt (by simpa [Nat.succ_eq_add_one] using h1)
    _ ≤ 2 ^ (3 * (Nat.log 2 P / 3 + 1)) := Nat.pow_le_pow_right (by norm_num : 0 < 2) h2
    _ = (2 ^ (Nat.log 2 P / 3 + 1)) ^ 3 := by rw [mul_comm 3 (Nat.log 2 P / 3 + 1), pow_mul]

/-- An integer above `10^K` times the cube root of `p`. -/
private lemma cube_root_le_of_pow_le_q4z7m {p K X : ℕ} (hX : p * (10 : ℕ) ^ (3 * K) ≤ X ^ 3) :
    (10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) := by
  have hb : (0 : ℝ) ≤ (10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hle : ((10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ ((X : ℝ)) ^ 3 := by
    rw [cube_of_scaled_root_q4z7m]; exact_mod_cast hX
  exact (pow_le_pow_iff_left₀ hb hX0 (by norm_num : (3 : ℕ) ≠ 0)).mp hle

/-- The integer below `X` is below `10^K` times the cube root of `p`. -/
private lemma sub_one_lt_cube_root_q4z7m {p K X : ℕ} (hX : (X - 1) ^ 3 < p * (10 : ℕ) ^ (3 * K))
    (hX0 : 0 < X) : ((X - 1 : ℕ) : ℝ) < (10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ) := by
  have hb : (0 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : ((X - 1 : ℕ) : ℝ) ^ 3 < p * (10 : ℝ) ^ (3 * K) := by
    have : ((X - 1 : ℕ) : ℝ) ^ 3 = (((X - 1) ^ 3 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hX
  have hlt : ((X - 1 : ℕ) : ℝ) ^ 3 < ((10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [cube_of_scaled_root_q4z7m]; exact hm
  exact (pow_lt_pow_iff_left₀ hb (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp hlt

/-- The integer below `X` is at most `10^K` times the cube root of `p`. -/
private lemma sub_one_le_cube_root_q4z7m {p K X : ℕ} (hX : (X - 1) ^ 3 ≤ p * (10 : ℕ) ^ (3 * K))
    (hX0 : 0 < X) : ((X - 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ) := by
  have hb : (0 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by positivity
  have hm : ((X - 1 : ℕ) : ℝ) ^ 3 ≤ p * (10 : ℝ) ^ (3 * K) := by
    have : ((X - 1 : ℕ) : ℝ) ^ 3 = (((X - 1) ^ 3 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hX
  have hle : ((X - 1 : ℕ) : ℝ) ^ 3 ≤ ((10 : ℝ) ^ K * (p : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [cube_of_scaled_root_q4z7m]; exact hm
  exact (pow_le_pow_iff_left₀ hb (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp hle

/-- The Newton integer exceeds `10 ^ 12`. -/
private lemma X_gt_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) : (10 ^ 12 : ℕ) < X := by
  have hlt : (((10 ^ 12 : ℕ) : ℝ)) ^ 3 < ((X : ℝ)) ^ 3 := by
    have he : (((10 ^ 12 : ℕ) : ℝ)) ^ 3 = ((10 ^ 36 : ℕ) : ℝ) := by norm_num
    rw [he]
    calc ((10 ^ 36 : ℕ) : ℝ) < ((2 * 10 ^ 36 : ℕ) : ℝ) := by norm_num
      _ ≤ ((n * 10 ^ 36 : ℕ) : ℝ) := by
        have : (2 * 10 ^ 36 : ℕ) ≤ n * 10 ^ 36 := Nat.mul_le_mul_right _ (by omega)
        exact_mod_cast this
      _ ≤ ((X : ℝ)) ^ 3 := by exact_mod_cast hX
  have := (pow_lt_pow_iff_left₀ (Nat.cast_nonneg (10 ^ 12 : ℕ)) (Nat.cast_nonneg X) (by norm_num : (3 : ℕ) ≠ 0)).mp hlt
  exact_mod_cast this

/-- The real cube root of `n` is at most `X / 10 ^ 12`. -/
private lemma root_le_q4z7m (n X : ℕ) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    ((n : ℝ) ^ (1 / 3 : ℝ)) ≤ ((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) := by
  have hT : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) := by positivity
  apply (le_div_iff₀ hT).mpr
  calc ((n : ℝ) ^ (1 / 3 : ℝ)) * ((10 ^ 12 : ℕ) : ℝ) = ((10 ^ 12 : ℕ) : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ)) := mul_comm _ _
    _ ≤ (X : ℝ) := by
      have h := cube_root_le_of_pow_le_q4z7m (K := 12) hX
      have hc : ((10 ^ 12 : ℕ) : ℝ) = (10 : ℝ) ^ 12 := by norm_num
      rw [hc]
      exact h



/-! ### The head product: a running-integer ceiling fold -/

/-- One ceiling step: `a * N / D ≤ ⌈a * N / D⌉`. -/
private lemma ceil_step_le_q4z7m (a N D : ℕ) (hD : 0 < D) :
    (a : ℝ) * (N : ℝ) / (D : ℝ) ≤ (((a * N + D - 1) / D : ℕ) : ℝ) := by
  have hdiv : a * N <= ((a * N + D - 1) / D) * D := by
    have hd := Nat.div_add_mod' (a * N + D - 1) D
    have hm := Nat.mod_lt (a * N + D - 1) hD
    generalize a * N = P at hd hm ⊢
    generalize (P + (D - 1)) / D * D = Z at hd ⊢
    omega
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  push_cast
  exact_mod_cast hdiv

/-- Multiplying the running integer by anything at most `N / D` stays below the ceiling step. -/
private lemma mul_le_step_q4z7m (acc : ℕ) (v : ℝ) (N D : ℕ) (hv : v ≤ (N : ℝ) / (D : ℝ)) (hD : 0 < D) :
    (acc : ℝ) * v ≤ (((acc * N + D - 1) / D : ℕ) : ℝ) :=
  calc (acc : ℝ) * v ≤ (acc : ℝ) * ((N : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg acc)
    _ = ((acc : ℝ) * (N : ℝ)) / (D : ℝ) := (mul_div_assoc (acc : ℝ) (N : ℝ) (D : ℝ)).symm
    _ ≤ (((acc * N + D - 1) / D : ℕ) : ℝ) := ceil_step_le_q4z7m acc N D hD

/-- The product of the values `f n` along a list is at most the running-integer fold,
step by step. -/
private lemma prod_le_foldl_q4z7m (step : ℕ → ℕ → ℕ) (f : ℕ → ℝ) (a : ℕ) (l : List ℕ)
    (hf : ∀ n ∈ l, 0 ≤ f n ∧ ∀ acc : ℕ, (acc : ℝ) * f n ≤ ((step acc n : ℕ) : ℝ)) :
    (a : ℝ) * (l.map f).prod ≤ ((List.foldl step a l : ℕ) : ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons n t ih =>
    obtain ⟨hn0, hn⟩ := hf n (List.mem_cons_self ..)
    rw [List.map_cons, List.prod_cons, List.foldl_cons]
    have h2 : ((a : ℝ) * f n) * (t.map f).prod ≤ ((step a n : ℕ) : ℝ) * (t.map f).prod :=
      mul_le_mul_of_nonneg_right (hn a) (by
        apply List.prod_nonneg
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨m, hm, rfl⟩ := hx
        exact (hf m (by simp [hm])).1)
    calc (a : ℝ) * (f n * (t.map f).prod) = ((a : ℝ) * f n) * (t.map f).prod := by ring
      _ ≤ ((step a n : ℕ) : ℝ) * (t.map f).prod := h2
      _ ≤ _ := ih _ (fun m hm => hf m (by simp [hm]))

/-- The primes of an interval above 252, as the gcd filter of a range list, with their bounds. -/
private lemma mem_block_iff_q4z7m (base len n : ℕ) :
    n ∈ ((List.range len).filter (fun i => decide (Nat.gcd (base + i)
        64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map
        (fun i => base + i) ↔ (base ≤ n ∧ n < base + len ∧
          Nat.gcd n 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1) := by
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, hg⟩, rfl⟩
    exact ⟨by omega, by omega, hg⟩
  · rintro ⟨h1, h2, hg⟩
    refine ⟨n - base, ⟨by omega, ?_⟩, by omega⟩
    simpa [show base + (n - base) = n by omega] using hg

/-- The gcd filter of a range list, mapped by a translation, has no duplicates. -/
private lemma nodup_block_q4z7m (base len : ℕ) :
    (((List.range len).filter (fun i => decide (Nat.gcd (base + i)
        64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map
        (fun i => base + i)).Nodup :=
  (List.Nodup.map (fun a b h => by
    change base + a = base + b at h
    omega) (List.Nodup.filter _ List.nodup_range))

/-- Concatenating a list below a second, disjoint by value, keeps no duplicates. -/
private lemma nodup_append_of_lt_q4z7m (l₁ l₂ : List ℕ) (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂, x < y) : (l₁ ++ l₂).Nodup :=
  List.nodup_append'.mpr ⟨h₁, h₂, List.disjoint_iff_ne.mpr (fun x hx y hy hxy => by
    have := h x hx y hy
    omega)⟩

/-- The local mass of an odd prime, with `r` its real cube root. -/
private lemma localMass_odd_q4z7m (p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) :
    localMass p = 4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2)) +
      ((3 * (p : ℝ) + 2) * ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) +
      2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hsub : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ p)
  unfold localMass mass
  rw [g_odd_prime p hp (by omega), g_odd_prime_sq p hp (by omega), g_odd_prime_cube p hp (by omega)]
  have ha1 : (0 : ℝ) < 4 / ((p : ℝ) * ((p : ℝ) - 2)) := by positivity
  have ha2 : (0 : ℝ) < (3 * (p : ℝ) + 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) := by positivity
  have ha3 : (0 : ℝ) < 2 / (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) := by positivity
  have e2 : ((-3 * (p : ℝ) - 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 2))) =
      -((3 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 2))) := by ring
  rw [e2, abs_neg, abs_of_pos ha2, abs_of_pos ha1, abs_of_pos ha3, root_pow p 2, root_pow p 3, root_cube p]
  have hd0 : ((p : ℝ) * ((p : ℝ) - 2)) ≠ 0 := by positivity
  have hd1 : ((p : ℝ) ^ 2 * ((p : ℝ) - 2)) ≠ 0 := by positivity
  field_simp [hd0, hd1] <;> ring

/-- One odd prime: `1 + localMass p` is at most the rational with numerator `D + W` and
denominator `D`, where `X` is above `10 ^ 12` times the cube root of `p`. -/
private lemma one_add_localMass_le_q4z7m (p X : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p)
    (hX : p * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    1 + localMass p ≤ (((p ^ 2 * (p - 2) * 10 ^ 24 + (4 * X * 10 ^ 12 * p + (3 * p + 2) * X ^ 2 + 2 * 10 ^ 24 * p)) : ℕ) : ℝ) /
      ((p ^ 2 * (p - 2) * 10 ^ 24 : ℕ) : ℝ) := by
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hT : (0 : ℝ) < (10 : ℝ) ^ 12 := by positivity
  have hT2 : (0 : ℝ) < (10 : ℝ) ^ 24 := by positivity
  have hr : ((p : ℝ) ^ (1 / 3 : ℝ)) ≤ (X : ℝ) / (10 : ℝ) ^ 12 := by
    apply (le_div_iff₀ hT).mpr
    calc ((p : ℝ) ^ (1 / 3 : ℝ)) * (10 : ℝ) ^ 12 = (10 : ℝ) ^ 12 * ((p : ℝ) ^ (1 / 3 : ℝ)) := mul_comm _ _
      _ ≤ (X : ℝ) := cube_root_le_of_pow_le_q4z7m hX
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hd : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by positivity
  have hd2 : (0 : ℝ) < ((p : ℝ) ^ 2) * ((p : ℝ) - 2) := by positivity
  have hXle : (0 : ℝ) ≤ (X : ℝ) / (10 : ℝ) ^ 12 := by positivity
  have hstep : 1 + localMass p ≤ 1 +
      4 * ((X : ℝ) / (10 : ℝ) ^ 12) / ((p : ℝ) * ((p : ℝ) - 2)) +
      ((3 * (p : ℝ) + 2) * ((X : ℝ) / (10 : ℝ) ^ 12) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) +
      2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    rw [localMass_odd_q4z7m p hp h3]
    have h1 : 4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2)) ≤
        4 * ((X : ℝ) / (10 : ℝ) ^ 12) / ((p : ℝ) * ((p : ℝ) - 2)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) hd.le
    have h2 : ((3 * (p : ℝ) + 2) * ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) ≤
        ((3 * (p : ℝ) + 2) * ((X : ℝ) / (10 : ℝ) ^ 12) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) := by
      apply div_le_div_of_nonneg_right _ hd2.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hr 2
    linarith
  calc 1 + localMass p ≤ 1 +
      4 * ((X : ℝ) / (10 : ℝ) ^ 12) / ((p : ℝ) * ((p : ℝ) - 2)) +
      ((3 * (p : ℝ) + 2) * ((X : ℝ) / (10 : ℝ) ^ 12) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) +
      2 / ((p : ℝ) * ((p : ℝ) - 2)) := hstep
    _ ≤ _ := ?_
  have hcast : (((p ^ 2 * (p - 2) * 10 ^ 24 + (4 * X * 10 ^ 12 * p + (3 * p + 2) * X ^ 2 + 2 * 10 ^ 24 * p)) : ℕ) : ℝ) =
      (p : ℝ) ^ 2 * ((p : ℝ) - 2) * (10 : ℝ) ^ 24 +
        (4 * (X : ℝ) * (10 : ℝ) ^ 12 * p + (3 * p + 2) * (X : ℝ) ^ 2 + 2 * (10 : ℝ) ^ 24 * p) := by
    have hs : (((p - 2 : ℕ) : ℝ)) = (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ p)
    push_cast
    rw [hs]
    ring
  have hcastD : (((p ^ 2 * (p - 2) * 10 ^ 24 : ℕ) : ℝ)) = (p : ℝ) ^ 2 * ((p : ℝ) - 2) * (10 : ℝ) ^ 24 := by
    have hs : (((p - 2 : ℕ) : ℝ)) = (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ p)
    push_cast
    rw [hs]
    ring
  have h12 : (10 : ℝ) ^ 24 = (10 : ℝ) ^ 12 * (10 : ℝ) ^ 12 := by rw [← pow_add]
  rw [hcast, hcastD, h12]
  apply le_of_eq
  field_simp
  ring

/-- The factor at the prime 2. -/
private lemma localMass_two_q4z7m : 1 + localMass 2 = 3 / 2 + (3 / 4) * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hm : localMass 2 = |g 2| * ((2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) + |g 4| * ((4 : ℕ) : ℝ) ^ (1 / 3 : ℝ) +
      |g 8| * ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    unfold localMass mass
    norm_num only [Nat.reducePow]
  have h4 : ((4 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := root_pow 2 2
  have h8 : ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := root_pow 2 3
  have h8' : ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) := by
    rw [h8]
    have hrc := root_cube (2 : ℕ)
    norm_num at hrc ⊢
    exact hrc
  have hg4 : |g 4| = 3 / 4 := by rw [g_four]; norm_num
  have hg8 : |g 8| = 1 / 4 := by rw [g_eight]; norm_num
  have hg2 : |g 2| = 0 := by rw [g_two]; norm_num
  rw [hm, h4, h8', hg4, hg8, hg2]
  ring

/-- The factor at the prime 2 is at most a rational with integer numerator and denominator. -/
private lemma one_add_localMass_two_le_q4z7m (X : ℕ) (hX : 2 * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    (1 + localMass 2 : ℝ) ≤ (((6 * 10 ^ 24 + 3 * X ^ 2 : ℕ) : ℝ)) / (((4 * 10 ^ 24 : ℕ) : ℝ)) := by
  have hr : ((2 : ℝ) ^ (1 / 3 : ℝ)) ≤ ((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) := root_le_q4z7m 2 X hX
  rw [localMass_two_q4z7m]
  have e24 : ((10 ^ 24 : ℕ) : ℝ) = ((10 ^ 12 : ℕ) : ℝ) * ((10 ^ 12 : ℕ) : ℝ) := by norm_num
  have hval : (3 : ℝ) / 2 + (3 : ℝ) / 4 * ((X : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ 2 =
      (((6 * 10 ^ 24 + 3 * X ^ 2 : ℕ) : ℝ)) / (((4 * 10 ^ 24 : ℕ) : ℝ)) := by
    have hp : (((6 * 10 ^ 24 + 3 * X ^ 2 : ℕ) : ℝ)) = 6 * ((10 ^ 24 : ℕ) : ℝ) + 3 * ((X : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow X 2]
      push_cast
      ring
    have hp2 : (((4 * 10 ^ 24 : ℕ) : ℝ)) = 4 * ((10 ^ 24 : ℕ) : ℝ) := by rw [Nat.cast_mul]; push_cast; ring
    rw [hp, hp2, e24, div_pow]
    have ht : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) := by positivity
    have ht2 : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) * ((10 ^ 12 : ℕ) : ℝ) := by positivity
    field_simp
    ring
  calc (3 : ℝ) / 2 + (3 : ℝ) / 4 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤
        (3 : ℝ) / 2 + (3 : ℝ) / 4 * ((X : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ 2 :=
      add_le_add (le_rfl) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) by positivity) hr 2) (by norm_num))
    _ = _ := hval

/-- The primes below 65536 as one list: the primes below 252, then the gcd filters of eight ranges. -/
private lemma L_toFinset_q4z7m :
    (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ).toFinset = Nat.primesBelow 65536 := by
  ext n
  rw [List.mem_toFinset, Nat.mem_primesBelow]
  constructor
  · intro h
    have hdisj : n ∈ (([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ)) ∨ n ∈ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i)) ∨ n ∈ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i)) ∨ n ∈ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i)) ∨ n ∈ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i)) ∨ n ∈ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i)) ∨ n ∈ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i)) ∨ n ∈ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i)) ∨ n ∈ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i)) := by
      rcases List.mem_append.mp h with h | h
      · 
        rcases List.mem_append.mp h with h | h
        · 
          rcases List.mem_append.mp h with h | h
          · 
            rcases List.mem_append.mp h with h | h
            · 
              rcases List.mem_append.mp h with h | h
              · 
                rcases List.mem_append.mp h with h | h
                · 
                  rcases List.mem_append.mp h with h | h
                  · 
                    rcases List.mem_append.mp h with h | h
                    · 
                      exact Or.inl h
                    · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))
    rcases hdisj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · have hb0 := D251_le_q4z7m n h0
      exact ⟨by omega, D251_primes_q4z7m n h0⟩
    · have hb := (mem_block_iff_q4z7m 252 7940 n).mp h1
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
    · have hb := (mem_block_iff_q4z7m 8192 8192 n).mp h2
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
    · have hb := (mem_block_iff_q4z7m 16384 8192 n).mp h3
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
    · have hb := (mem_block_iff_q4z7m 24576 8192 n).mp h4
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
    · have hb := (mem_block_iff_q4z7m 32768 8192 n).mp h5
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
    · have hb := (mem_block_iff_q4z7m 40960 8192 n).mp h6
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
    · have hb := (mem_block_iff_q4z7m 49152 8192 n).mp h7
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
    · have hb := (mem_block_iff_q4z7m 57344 8192 n).mp h8
      exact ⟨by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mpr hb.2.2⟩
  · rintro ⟨hn, hp⟩
    by_cases hb : 57344 ≤ n
    · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 57344 8192 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
    · refine List.mem_append.mpr (Or.inl ?_)
      by_cases hb : 49152 ≤ n
      · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 49152 8192 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
      · refine List.mem_append.mpr (Or.inl ?_)
        by_cases hb : 40960 ≤ n
        · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 40960 8192 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
        · refine List.mem_append.mpr (Or.inl ?_)
          by_cases hb : 32768 ≤ n
          · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 32768 8192 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
          · refine List.mem_append.mpr (Or.inl ?_)
            by_cases hb : 24576 ≤ n
            · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 24576 8192 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
            · refine List.mem_append.mpr (Or.inl ?_)
              by_cases hb : 16384 ≤ n
              · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 16384 8192 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
              · refine List.mem_append.mpr (Or.inl ?_)
                by_cases hb : 8192 ≤ n
                · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 8192 8192 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
                · refine List.mem_append.mpr (Or.inl ?_)
                  by_cases hb : 252 ≤ n
                  · exact List.mem_append.mpr (Or.inr ((mem_block_iff_q4z7m 252 7940 n).mpr ⟨hb, by omega, (prime_iff_gcd_large_251_q4z7m n (by omega) (by omega)).mp hp⟩))
                  · exact List.mem_append.mpr (Or.inl (mem_D251_of_prime_q4z7m n (by omega) hp))

private lemma L_nodup_q4z7m : (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ).Nodup := by
  have b0 : ∀ x ∈ (([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) : List ℕ), x < 252 := fun x hx => by
    have := D251_le_q4z7m x hx
    omega
  have b1 : ∀ x ∈ ((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) : List ℕ), x < 8192 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_trans (b0 x h) (by norm_num : (252 : ℕ) < 8192)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 252 7940 x).mp h).2.1 (by norm_num)
  have n1 : ((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ D251_nodup_q4z7m (nodup_block_q4z7m 252 7940) (fun x hx y hy => by
      have hx' := b0 x hx
      have hy' := ((mem_block_iff_q4z7m 252 7940 y).mp hy).1
      omega)
  have b2 : ∀ x ∈ (((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) : List ℕ), x < 16384 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_of_lt_of_le (b1 x h) (by norm_num)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 8192 8192 x).mp h).2.1 (by norm_num)
  have n2 : (((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ n1 (nodup_block_q4z7m 8192 8192) (fun x hx y hy => by
      have hx' := b1 x hx
      have hy' := ((mem_block_iff_q4z7m 8192 8192 y).mp hy).1
      omega)
  have b3 : ∀ x ∈ ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) : List ℕ), x < 24576 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_of_lt_of_le (b2 x h) (by norm_num)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 16384 8192 x).mp h).2.1 (by norm_num)
  have n3 : ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ n2 (nodup_block_q4z7m 16384 8192) (fun x hx y hy => by
      have hx' := b2 x hx
      have hy' := ((mem_block_iff_q4z7m 16384 8192 y).mp hy).1
      omega)
  have b4 : ∀ x ∈ (((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) : List ℕ), x < 32768 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_of_lt_of_le (b3 x h) (by norm_num)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 24576 8192 x).mp h).2.1 (by norm_num)
  have n4 : (((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ n3 (nodup_block_q4z7m 24576 8192) (fun x hx y hy => by
      have hx' := b3 x hx
      have hy' := ((mem_block_iff_q4z7m 24576 8192 y).mp hy).1
      omega)
  have b5 : ∀ x ∈ ((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) : List ℕ), x < 40960 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_of_lt_of_le (b4 x h) (by norm_num)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 32768 8192 x).mp h).2.1 (by norm_num)
  have n5 : ((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ n4 (nodup_block_q4z7m 32768 8192) (fun x hx y hy => by
      have hx' := b4 x hx
      have hy' := ((mem_block_iff_q4z7m 32768 8192 y).mp hy).1
      omega)
  have b6 : ∀ x ∈ (((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) : List ℕ), x < 49152 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_of_lt_of_le (b5 x h) (by norm_num)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 40960 8192 x).mp h).2.1 (by norm_num)
  have n6 : (((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ n5 (nodup_block_q4z7m 40960 8192) (fun x hx y hy => by
      have hx' := b5 x hx
      have hy' := ((mem_block_iff_q4z7m 40960 8192 y).mp hy).1
      omega)
  have b7 : ∀ x ∈ ((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) : List ℕ), x < 57344 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_of_lt_of_le (b6 x h) (by norm_num)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 49152 8192 x).mp h).2.1 (by norm_num)
  have n7 : ((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ n6 (nodup_block_q4z7m 49152 8192) (fun x hx y hy => by
      have hx' := b6 x hx
      have hy' := ((mem_block_iff_q4z7m 49152 8192 y).mp hy).1
      omega)
  have b8 : ∀ x ∈ (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ), x < 65536 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lt_of_lt_of_le (b7 x h) (by norm_num)
    · exact lt_of_lt_of_le ((mem_block_iff_q4z7m 57344 8192 x).mp h).2.1 (by norm_num)
  have n8 : (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ).Nodup :=
    nodup_append_of_lt_q4z7m _ _ n7 (nodup_block_q4z7m 57344 8192) (fun x hx y hy => by
      have hx' := b7 x hx
      have hy' := ((mem_block_iff_q4z7m 57344 8192 y).mp hy).1
      omega)
  exact n8

/-- The head product below 65536: the Euler factors at the primes below 65536 are at most `A / 10 ^ 15`. -/
theorem H_head_prod_le_q4z7m :
    (∏ p ∈ Nat.primesBelow 65536, (1 + localMass p)) ≤ ((246856252154497982 : ℕ) : ℝ) / ((10 ^ 15 : ℕ) : ℝ) := by
  have hT15 : (0 : ℝ) < ((10 ^ 15 : ℕ) : ℝ) := by positivity
  have hv0 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) (10 ^ 15) ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) = 205107472632927386 := by
    decide +kernel
  have hv1 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 205107472632927386 (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i)) = 241089011483692330 := by
    decide +kernel
  have hv2 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 241089011483692330 (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i)) = 243624068196584923 := by
    decide +kernel
  have hv3 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 243624068196584923 (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i)) = 244780304460202044 := by
    decide +kernel
  have hv4 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 244780304460202044 (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i)) = 245476360387420397 := by
    decide +kernel
  have hv5 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 245476360387420397 (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i)) = 245966004145518703 := by
    decide +kernel
  have hv6 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 245966004145518703 (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i)) = 246333050213034297 := by
    decide +kernel
  have hv7 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 246333050213034297 (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i)) = 246625585716743912 := by
    decide +kernel
  have hv8 : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) 246625585716743912 (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i)) = 246856252154497982 := by
    decide +kernel
  have hfold : List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) (10 ^ 15) (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ) = 246856252154497982 := by
    simp only [List.foldl_append]
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
  have hprod : ((10 ^ 15 : ℕ) : ℝ) * (((((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ)).map (fun n => (1 + localMass n : ℝ))).prod ≤
      ((List.foldl (fun (a : ℕ) (n : ℕ) => if n = 2 then (a * (6 * 10 ^ 24 + 3 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) ^ 2) + 4 * 10 ^ 24 - 1) / (4 * 10 ^ 24) else (a * (n ^ 2 * (n - 2) * 10 ^ 24 + (4 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) * 10 ^ 12 * n + (3 * n + 2) * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 + 2 * 10 ^ 24 * n)) + (n ^ 2 * (n - 2) * 10 ^ 24) - 1) / (n ^ 2 * (n - 2) * 10 ^ 24)) (10 ^ 15) (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ) : ℕ) : ℝ) := by
    refine prod_le_foldl_q4z7m _ _ _ _ (fun n hn => ⟨by linarith [localMass_nonneg n], fun acc => ?_⟩)
    have hmem : n ∈ Nat.primesBelow 65536 := L_toFinset_q4z7m ▸ List.mem_toFinset.mpr hn
    have hp : Nat.Prime n := Nat.prime_of_mem_primesBelow hmem
    have hn0 : 0 < n := Nat.Prime.pos hp
    have hX : n * (10 : ℕ) ^ 36 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ^ 3 :=
      newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by positivity))
    by_cases h2 : n = 2
    · subst h2
      rw [if_pos rfl]
      exact mul_le_step_q4z7m acc _ _ _ (one_add_localMass_two_le_q4z7m _ hX) (by positivity)
    · rw [if_neg h2]
      have hn3 : 2 < n := by have := Nat.Prime.two_le hp; omega
      have hd : 0 < n ^ 2 * (n - 2) * 10 ^ 24 := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.sub_pos_of_lt hn3)) (by positivity)
      exact mul_le_step_q4z7m acc _ _ _ (one_add_localMass_le_q4z7m n _ hp (by omega) hX) hd
  rw [← L_toFinset_q4z7m, List.prod_toFinset _ L_nodup_q4z7m]
  apply (le_div_iff₀ hT15).mpr
  calc (((((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ)).map (fun n => (1 + localMass n : ℝ))).prod * ((10 ^ 15 : ℕ) : ℝ) =
        ((10 ^ 15 : ℕ) : ℝ) * (((((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ)).map (fun n => (1 + localMass n : ℝ))).prod := mul_comm _ _
    _ ≤ _ := hprod
    _ = ((246856252154497982 : ℕ) : ℝ) := by rw [hfold]


/-! ### The head sums: lower bounds for the logarithm terms below 65536 -/

/-- One rounded atanh term is at most the exact term. -/
private lemma floor_term_le_q4z7m (u v k : ℕ) (hv : 0 < v) :
    (@Nat.cast ℝ _ ((10 ^ 25 * 2 * u ^ (2 * k + 1)) / (v ^ (2 * k + 1) * (2 * k + 1)))) / (@Nat.cast ℝ _ (10 ^ 25)) ≤ (@Nat.cast ℝ _ (2 * u ^ (2 * k + 1))) / (@Nat.cast ℝ _ (v ^ (2 * k + 1) * (2 * k + 1))) := by
  have hm := Nat.mul_div_le (10 ^ 25 * 2 * u ^ (2 * k + 1)) (v ^ (2 * k + 1) * (2 * k + 1))
  have hz : (0 : ℝ) < (@Nat.cast ℝ _ (10 ^ 25)) := by norm_num
  have hD : (0 : ℝ) < (@Nat.cast ℝ _ (v ^ (2 * k + 1) * (2 * k + 1))) := by positivity
  rw [div_le_div_iff₀ hz hD]
  calc (@Nat.cast ℝ _ ((10 ^ 25 * 2 * u ^ (2 * k + 1)) / (v ^ (2 * k + 1) * (2 * k + 1)))) * (@Nat.cast ℝ _ (v ^ (2 * k + 1) * (2 * k + 1))) = (@Nat.cast ℝ _ ((v ^ (2 * k + 1) * (2 * k + 1)) * ((10 ^ 25 * 2 * u ^ (2 * k + 1)) / (v ^ (2 * k + 1) * (2 * k + 1))))) := by push_cast; ring
    _ ≤ (@Nat.cast ℝ _ (10 ^ 25 * 2 * u ^ (2 * k + 1))) := by exact_mod_cast hm
    _ = (@Nat.cast ℝ _ (2 * u ^ (2 * k + 1))) * (@Nat.cast ℝ _ (10 ^ 25)) := by push_cast; ring

/-- `y / (2 - y) ≤ x / (2 - x)` for `0 ≤ y ≤ x ≤ 1/2`. -/
private lemma div_two_sub_mono_q4z7m (y x : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1 / 2) :
    y / (2 - y) ≤ x / (2 - x) := by
  have h1 : (0 : ℝ) < 2 - x := by linarith
  have h2 : (0 : ℝ) < 2 - y := by linarith
  rw [div_le_div_iff₀ h2 h1]
  have e1 : y * (2 - x) = 2 * y - y * x := by ring
  have e2 : x * (2 - y) = 2 * x - y * x := by ring
  linarith

/-- The logarithm term is at least fifteen rounded terms of the atanh series of `x / (2 - x)`. -/
private lemma neg_log_ge_q4z7m (x : ℝ) (u v : ℕ) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (hv : 0 < v)
    (huv : ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) ≤ x / (2 - x)) :
    ((∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * u ^ (2 * k + 1) / (v ^ (2 * k + 1) * (2 * k + 1))) : ℕ) : ℝ) /
      ((10 ^ 25 : ℕ) : ℝ) ≤ -Real.log (1 - x) := by
  have h2x : (0 : ℝ) < 2 - x := by linarith
  have hz0 : (0 : ℝ) ≤ x / (2 - x) := by positivity
  have hz1 : x / (2 - x) ≤ 1 / 3 := by
    apply (div_le_iff₀ h2x).mpr
    nlinarith
  have hid : -Real.log (1 - x) = Real.log (1 + x / (2 - x)) - Real.log (1 - x / (2 - x)) := by
    rw [← Real.log_div (by linarith : (1 : ℝ) + x / (2 - x) ≠ 0) (by linarith : (1 : ℝ) - x / (2 - x) ≠ 0)]
    have e1 : (1 : ℝ) + x / (2 - x) = 2 / (2 - x) := by field_simp <;> ring
    have e2 : (1 : ℝ) - x / (2 - x) = 2 * (1 - x) / (2 - x) := by field_simp <;> ring
    have e : (1 + x / (2 - x)) / (1 - x / (2 - x)) = (1 - x)⁻¹ := by
      rw [e1, e2]; field_simp <;> ring
    rw [e, Real.log_inv]
  rw [hid]
  have hu0 : (0 : ℝ) ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) := by positivity
  have hsum : (∑ k ∈ Finset.range 15, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) ^ (2 * k + 1)) ≤
      ∑ k ∈ Finset.range 15, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (x / (2 - x)) ^ (2 * k + 1) := by
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ hu0 huv (2 * k + 1)
  have hsplit : (@Nat.cast ℝ _ (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * u ^ (2 * k + 1) / (v ^ (2 * k + 1) * (2 * k + 1))))) / (@Nat.cast ℝ _ (10 ^ 25)) = ∑ k ∈ Finset.range 15, ((@Nat.cast ℝ _ (10 ^ 25 * 2 * u ^ (2 * k + 1) / (v ^ (2 * k + 1) * (2 * k + 1)))) / (@Nat.cast ℝ _ (10 ^ 25))) := by
    rw [Nat.cast_sum, ← Finset.sum_div]
  rw [hsplit]
  calc (∑ k ∈ Finset.range 15, ((@Nat.cast ℝ _ (10 ^ 25 * 2 * u ^ (2 * k + 1) / (v ^ (2 * k + 1) * (2 * k + 1)))) / (@Nat.cast ℝ _ (10 ^ 25)))) ≤
        ∑ k ∈ Finset.range 15, ((@Nat.cast ℝ _ (2 * u ^ (2 * k + 1))) / (@Nat.cast ℝ _ (v ^ (2 * k + 1) * (2 * k + 1)))) := by
        apply Finset.sum_le_sum
        intro k _
        exact floor_term_le_q4z7m u v k hv
    _ = ∑ k ∈ Finset.range 15, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) ^ (2 * k + 1) := by
        apply Finset.sum_congr rfl
        intro k _
        have hk : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        have hnum : ((2 * u ^ (2 * k + 1) : ℕ) : ℝ) = 2 * ((u : ℕ) : ℝ) ^ (2 * k + 1) := by push_cast; ring
        have hden : ((v ^ (2 * k + 1) * (2 * k + 1) : ℕ) : ℝ) = ((v : ℕ) : ℝ) ^ (2 * k + 1) * ((2 * k + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hb : ((v : ℕ) : ℝ) ^ (2 * k + 1) ≠ 0 := by
          intro h
          have hp : (0 : ℕ) < v ^ (2 * k + 1) := Nat.pow_pos hv
          have : ((v : ℕ) : ℝ) ^ (2 * k + 1) = 0 := h
          have hp' : (0 : ℝ) < ((v ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hp
          have hcast : ((v ^ (2 * k + 1) : ℕ) : ℝ) = ((v : ℕ) : ℝ) ^ (2 * k + 1) := by push_cast; ring
          rw [hcast] at hp'
          linarith
        have hc : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [hnum, hden, hk, div_pow]
        field_simp [hb, hc] <;> ring
    _ ≤ _ := hsum
    _ ≤ _ := (atanh_bounds_f7q4z7m (x / (2 - x)) hz0 hz1 15).1

/-- `(n ^ (-a / 3)) = 1 / (n ^ q * r ^ a')` when `a = 3 q + a'`. -/
private lemma rpow_third_inv_q4z7m (n a q a' : ℕ) (hn : 0 < n) (ha : a = 3 * q + a') :
    ((n : ℝ)) ^ (-((((a : ℕ) : ℝ)) / 3)) = 1 / (((n : ℝ) ^ (q : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (-((((a : ℕ) : ℝ)) / 3)) = (-(q : ℝ)) + (-(↑a' : ℝ)) / 3 := by
    rw [ha]; push_cast; ring
  rw [he, Real.rpow_add hn']
  have h1 : ((n : ℝ)) ^ (-(q : ℝ)) = ((n : ℝ) ^ (q : ℕ))⁻¹ := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow]
  have h2 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ) = ((n : ℝ)) ^ (((a' : ℕ) : ℝ) / 3 : ℝ) := by
    rw [show (((a' : ℕ) : ℝ) / 3 : ℝ) = (1 / 3 : ℝ) * ((a' : ℕ) : ℝ) by ring, Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  have hneg : (-(↑a' : ℕ) / 3 : ℝ) = -(((a' : ℕ) : ℝ) / 3 : ℝ) := by ring
  have h3 : ((n : ℝ)) ^ (-(↑a' : ℕ) / 3 : ℝ) = (((n : ℝ)) ^ (((a' : ℕ) : ℝ) / 3 : ℝ))⁻¹ := by
    rw [hneg]; exact Real.rpow_neg (by linarith) _
  rw [h1, h3, ← h2]
  have e : 1 / (((n : ℝ) ^ (q : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ))) =
      (((n : ℝ) ^ (q : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ)))⁻¹ := one_div _
  rw [e, mul_inv_rev]
  ring

/-- With the root at most `X / T`, `1 / (n ^ q * (X / T) ^ a') ≤ 1 / (n ^ q * r ^ a')`. -/
private lemma inv_root_ge_q4z7m (n X q a' : ℕ) (hn : 0 < n) (hX : 0 < X) (hr : ((n : ℝ) ^ (1 / 3 : ℝ)) ≤ ((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) :
    1 / (((n : ℝ) ^ (q : ℕ)) * (((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (a' : ℕ)) ≤
      1 / (((n : ℝ) ^ (q : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ))) := by
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hX' : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hT : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) := by positivity
  apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((n : ℝ) ^ (q : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ hr0 hr a'

/-- The exponent `a / 3` is at most `n ^ (-1)`, hence at most `1 / 2` for `n ≥ 2`. -/
private lemma rpow_third_small_q4z7m (n a : ℕ) (hn : 2 ≤ n) (ha : 3 ≤ a) :
    ((n : ℝ)) ^ (-((((a : ℕ) : ℝ)) / 3)) ≤ 1 / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha3 : (3 : ℝ) ≤ (a : ℕ) := by exact_mod_cast ha
  have hh : (1 : ℝ) ≤ ((a : ℕ) : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hexp : (-((((a : ℕ) : ℝ)) / 3)) ≤ -(1 : ℝ) := by
    have ha' : (3 : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast ha
    linarith
  have e1 : ((n : ℝ)) ^ (-(1 : ℝ)) = ((n : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by linarith) (1 : ℝ), Real.rpow_one]
  calc ((n : ℝ)) ^ (-((((a : ℕ) : ℝ)) / 3)) ≤ ((n : ℝ)) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn' hexp
    _ = ((n : ℝ))⁻¹ := e1
    _ = 1 / (n : ℝ) := (one_div (n : ℝ)).symm
    _ ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn2

/-- The exponent `4 / 3`: the rational below `x / (2 - x)`. -/
private lemma huv_a4_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    (((10 ^ 12 : ℕ) : ℝ)) / (((2 * n * X - 10 ^ 12 : ℕ) : ℝ)) ≤
      ((n : ℝ)) ^ (-((((4 : ℕ) : ℝ)) / 3)) / (2 - ((n : ℝ)) ^ (-((((4 : ℕ) : ℝ)) / 3))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : ((n : ℝ) ^ (1 / 3 : ℝ)) ≤ ((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) := root_le_q4z7m n X hX
  have hXgt : (10 ^ 12 : ℕ) < X := X_gt_q4z7m n X hn hX
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hxid : ((n : ℝ)) ^ (-((((4 : ℕ) : ℝ)) / 3)) = 1 / (((n : ℝ) ^ (1 : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (1 : ℕ))) :=
    rpow_third_inv_q4z7m n 4 1 1 (by omega) rfl
  have hle : 1 / (((n : ℝ) ^ (1 : ℕ)) * (((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (1 : ℕ)) ≤
      1 / (((n : ℝ) ^ (1 : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (1 : ℕ))) := inv_root_ge_q4z7m n X 1 1 (by omega) (by omega) hr
  simp only [pow_one] at hxid hle
  have hy : (((10 ^ 12 : ℕ) : ℝ)) / ((n : ℝ) * (X : ℝ)) ≤ ((n : ℝ)) ^ (-((((4 : ℕ) : ℝ)) / 3)) := by
    rw [hxid]
    calc (((10 ^ 12 : ℕ) : ℝ)) / ((n : ℝ) * (X : ℝ)) =
        1 / ((n : ℝ) * ((X : ℝ) / ((10 ^ 12 : ℕ) : ℝ))) := by field_simp [hn'.ne', ne_of_gt hX0] <;> ring
      _ ≤ _ := by simpa using hle
  have hy0 : (0 : ℝ) ≤ (((10 ^ 12 : ℕ) : ℝ)) / ((n : ℝ) * (X : ℝ)) := by positivity
  have hx2 : ((n : ℝ)) ^ (-((((4 : ℕ) : ℝ)) / 3)) ≤ 1 / 2 := rpow_third_small_q4z7m n 4 hn (by norm_num)
  have hcast : (((2 * n * X - 10 ^ 12 : ℕ) : ℝ)) = 2 * (n : ℝ) * (X : ℝ) - ((10 ^ 12 : ℕ) : ℝ) := by
    exact_mod_cast Nat.cast_sub (le_trans hXgt.le (by
      calc X = 1 * X := (one_mul X).symm
        _ ≤ 2 * n * X := Nat.mul_le_mul_right X (by omega : 1 ≤ 2 * n)))
  rw [hcast]
  have hident : (((10 ^ 12 : ℕ) : ℝ)) / (2 * (n : ℝ) * (X : ℝ) - ((10 ^ 12 : ℕ) : ℝ)) =
      ((((10 ^ 12 : ℕ) : ℝ)) / ((n : ℝ) * (X : ℝ))) / (2 - (((10 ^ 12 : ℕ) : ℝ)) / ((n : ℝ) * (X : ℝ))) := by
    field_simp [hn'.ne', ne_of_gt hX0] <;> ring
  rw [hident]
  exact div_two_sub_mono_q4z7m _ _ hy0 hy hx2

/-- The exponent `5 / 3`: the rational below `x / (2 - x)`. -/
private lemma huv_a5_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    (((10 ^ 24 : ℕ) : ℝ)) / (((2 * n * X ^ 2 - 10 ^ 24 : ℕ) : ℝ)) ≤
      ((n : ℝ)) ^ (-((((5 : ℕ) : ℝ)) / 3)) / (2 - ((n : ℝ)) ^ (-((((5 : ℕ) : ℝ)) / 3))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : ((n : ℝ) ^ (1 / 3 : ℝ)) ≤ ((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) := root_le_q4z7m n X hX
  have hXgt : (10 ^ 12 : ℕ) < X := X_gt_q4z7m n X hn hX
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hxid : ((n : ℝ)) ^ (-((((5 : ℕ) : ℝ)) / 3)) = 1 / (((n : ℝ) ^ (1 : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))) :=
    rpow_third_inv_q4z7m n 5 1 2 (by omega) rfl
  have hle : 1 / (((n : ℝ) ^ (1 : ℕ)) * (((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (2 : ℕ)) ≤
      1 / (((n : ℝ) ^ (1 : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ))) := inv_root_ge_q4z7m n X 1 2 (by omega) (by omega) hr
  simp only [pow_one] at hxid hle
  have hy : (((10 ^ 24 : ℕ) : ℝ)) / ((n : ℝ) * ((X : ℕ) : ℝ) ^ (2 : ℕ)) ≤ ((n : ℝ)) ^ (-((((5 : ℕ) : ℝ)) / 3)) := by
    rw [hxid]
    have e24 : ((10 ^ 24 : ℕ) : ℝ) = ((10 ^ 12 : ℕ) : ℝ) * ((10 ^ 12 : ℕ) : ℝ) := by norm_num
    calc (((10 ^ 24 : ℕ) : ℝ)) / ((n : ℝ) * ((X : ℕ) : ℝ) ^ (2 : ℕ)) =
        1 / ((n : ℝ) * (((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (2 : ℕ)) := by
          rw [e24, div_pow] <;> field_simp [hn'.ne', ne_of_gt hX0] <;> ring
      _ ≤ _ := by simpa using hle
  have hy0 : (0 : ℝ) ≤ (((10 ^ 24 : ℕ) : ℝ)) / ((n : ℝ) * ((X : ℕ) : ℝ) ^ (2 : ℕ)) := by positivity
  have hx2 : ((n : ℝ)) ^ (-((((5 : ℕ) : ℝ)) / 3)) ≤ 1 / 2 := rpow_third_small_q4z7m n 5 hn (by norm_num)
  have hpow : (10 ^ 12 : ℕ) ^ 2 = 10 ^ 24 := by rw [← pow_mul]
  have hsq : (10 ^ 24 : ℕ) < X ^ 2 := by rw [← hpow]; exact Nat.pow_lt_pow_left hXgt (by norm_num : (2 : ℕ) ≠ 0)
  have hcast : (((2 * n * X ^ 2 - 10 ^ 24 : ℕ) : ℝ)) = 2 * (n : ℝ) * ((X : ℕ) : ℝ) ^ (2 : ℕ) - ((10 ^ 24 : ℕ) : ℝ) := by
    exact_mod_cast Nat.cast_sub (le_trans hsq.le (by
      calc X ^ 2 = 1 * X ^ 2 := (one_mul _).symm
        _ ≤ 2 * n * X ^ 2 := Nat.mul_le_mul_right (X ^ 2) (by omega : 1 ≤ 2 * n)))
  rw [hcast]
  have hident : (((10 ^ 24 : ℕ) : ℝ)) / (2 * (n : ℝ) * ((X : ℕ) : ℝ) ^ (2 : ℕ) - ((10 ^ 24 : ℕ) : ℝ)) =
      ((((10 ^ 24 : ℕ) : ℝ)) / ((n : ℝ) * ((X : ℕ) : ℝ) ^ (2 : ℕ))) /
        (2 - (((10 ^ 24 : ℕ) : ℝ)) / ((n : ℝ) * ((X : ℕ) : ℝ) ^ (2 : ℕ))) := by
    field_simp [hn'.ne', ne_of_gt hX0] <;> ring
  rw [hident]
  exact div_two_sub_mono_q4z7m _ _ hy0 hy hx2

/-- The exponent `7 / 3`: the rational below `x / (2 - x)`. -/
private lemma huv_a7_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    (((10 ^ 12 : ℕ) : ℝ)) / (((2 * n ^ 2 * X - 10 ^ 12 : ℕ) : ℝ)) ≤
      ((n : ℝ)) ^ (-((((7 : ℕ) : ℝ)) / 3)) / (2 - ((n : ℝ)) ^ (-((((7 : ℕ) : ℝ)) / 3))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : ((n : ℝ) ^ (1 / 3 : ℝ)) ≤ ((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) := root_le_q4z7m n X hX
  have hXgt : (10 ^ 12 : ℕ) < X := X_gt_q4z7m n X hn hX
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hxid : ((n : ℝ)) ^ (-((((7 : ℕ) : ℝ)) / 3)) = 1 / (((n : ℝ) ^ (2 : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (1 : ℕ))) :=
    rpow_third_inv_q4z7m n 7 2 1 (by omega) rfl
  have hle : 1 / (((n : ℝ) ^ (2 : ℕ)) * (((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (1 : ℕ)) ≤
      1 / (((n : ℝ) ^ (2 : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (1 : ℕ))) := inv_root_ge_q4z7m n X 2 1 (by omega) (by omega) hr
  simp only [pow_one] at hxid hle
  have hy : (((10 ^ 12 : ℕ) : ℝ)) / (((n : ℝ) ^ (2 : ℕ)) * (X : ℝ)) ≤ ((n : ℝ)) ^ (-((((7 : ℕ) : ℝ)) / 3)) := by
    rw [hxid]
    calc (((10 ^ 12 : ℕ) : ℝ)) / (((n : ℝ) ^ (2 : ℕ)) * (X : ℝ)) =
        1 / (((n : ℝ) ^ (2 : ℕ)) * ((X : ℝ) / ((10 ^ 12 : ℕ) : ℝ))) := by
          field_simp [hn'.ne', ne_of_gt hX0] <;> ring
      _ ≤ _ := by simpa using hle
  have hy0 : (0 : ℝ) ≤ (((10 ^ 12 : ℕ) : ℝ)) / (((n : ℝ) ^ (2 : ℕ)) * (X : ℝ)) := by positivity
  have hx2 : ((n : ℝ)) ^ (-((((7 : ℕ) : ℝ)) / 3)) ≤ 1 / 2 := rpow_third_small_q4z7m n 7 hn (by norm_num)
  have hcast : (((2 * n ^ 2 * X - 10 ^ 12 : ℕ) : ℝ)) = 2 * ((n : ℝ) ^ (2 : ℕ)) * (X : ℝ) - ((10 ^ 12 : ℕ) : ℝ) := by
    exact_mod_cast Nat.cast_sub (le_trans hXgt.le (by
      calc X = 1 * X := (one_mul X).symm
        _ ≤ 2 * n ^ 2 * X := Nat.mul_le_mul_right X (by
          have hs : (0 : ℕ) < 2 * n ^ 2 := by positivity
          omega)))
  rw [hcast]
  have hident : (((10 ^ 12 : ℕ) : ℝ)) / (2 * ((n : ℝ) ^ (2 : ℕ)) * (X : ℝ) - ((10 ^ 12 : ℕ) : ℝ)) =
      ((((10 ^ 12 : ℕ) : ℝ)) / (((n : ℝ) ^ (2 : ℕ)) * (X : ℝ))) /
        (2 - (((10 ^ 12 : ℕ) : ℝ)) / (((n : ℝ) ^ (2 : ℕ)) * (X : ℝ))) := by
    field_simp [hn'.ne', ne_of_gt hX0] <;> ring
  rw [hident]
  exact div_two_sub_mono_q4z7m _ _ hy0 hy hx2

/-- The exponent `2`: the rational equal to `x / (2 - x)`. -/
private lemma huv_a6_q4z7m (n : ℕ) (hn : 2 ≤ n) :
    ((1 : ℕ) : ℝ) / (((2 * n ^ 2 - 1 : ℕ) : ℝ)) ≤
      ((n : ℝ)) ^ (-((((6 : ℕ) : ℝ)) / 3)) / (2 - ((n : ℝ)) ^ (-((((6 : ℕ) : ℝ)) / 3))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : (-((((6 : ℕ) : ℝ)) / 3)) = -(2 : ℝ) := by norm_num
  have hx : ((n : ℝ)) ^ (-((((6 : ℕ) : ℝ)) / 3)) = 1 / ((n : ℝ) ^ (2 : ℕ)) := by
    rw [he, Real.rpow_neg (by linarith)]
    rw [Real.rpow_ofNat]
    exact (one_div _).symm
  have hcast : (((2 * n ^ 2 - 1 : ℕ) : ℝ)) = 2 * ((n : ℝ) ^ (2 : ℕ)) - 1 := by
    have hs : (0 : ℕ) < 2 * n ^ 2 := by positivity
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ 2 * n ^ 2)
  rw [hcast, hx, Nat.cast_one, one_div]
  have hn2 : (0 : ℝ) < (n : ℝ) ^ (2 : ℕ) := by positivity
  field_simp [hn2.ne'] <;> ring
  norm_num

/-- The denominator of the `4 / 3` head term is positive. -/
private lemma vpos_a4_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) : 0 < 2 * n * X - 10 ^ 12 := by
  have hXgt : (10 ^ 12 : ℕ) < X := X_gt_q4z7m n X hn hX
  have hle : X ≤ 2 * n * X := Nat.le_mul_of_pos_left X (by omega : (0 : ℕ) < 2 * n)
  omega

/-- The denominator of the `5 / 3` head term is positive. -/
private lemma vpos_a5_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) : 0 < 2 * n * X ^ 2 - 10 ^ 24 := by
  have hXgt : (10 ^ 12 : ℕ) < X := X_gt_q4z7m n X hn hX
  have hsquare : (10 ^ 12 : ℕ) ^ 2 < X ^ 2 := Nat.pow_lt_pow_left hXgt (by norm_num : (2 : ℕ) ≠ 0)
  have he : (10 ^ 12 : ℕ) ^ 2 = 10 ^ 24 := by rw [← pow_mul]
  have hle : X ^ 2 ≤ 2 * n * X ^ 2 := Nat.le_mul_of_pos_left (X ^ 2) (by omega : (0 : ℕ) < 2 * n)
  omega

/-- The denominator of the `7 / 3` head term is positive. -/
private lemma vpos_a7_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) : 0 < 2 * n ^ 2 * X - 10 ^ 12 := by
  have hXgt : (10 ^ 12 : ℕ) < X := X_gt_q4z7m n X hn hX
  have hle : X ≤ 2 * n ^ 2 * X := Nat.le_mul_of_pos_left X (by
    have h4 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    omega : (0 : ℕ) < 2 * n ^ 2)
  omega

/-- The denominator of the `6 / 3` head term is positive. -/
private lemma vpos_a6_q4z7m (n : ℕ) (hn : 2 ≤ n) : 0 < 2 * n ^ 2 - 1 := by
  have h4 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  omega

/-- The fourth-root logarithm term of a prime, from below. -/
private lemma head_term_a4_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    ((∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * X - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1))) : ℕ) : ℝ) /
      ((10 ^ 25 : ℕ) : ℝ) ≤ -Real.log (1 - ((n : ℝ)) ^ (-((((4 : ℕ) : ℝ)) / 3))) :=
  neg_log_ge_q4z7m _ (10 ^ 12) (2 * n * X - 10 ^ 12) (Real.rpow_nonneg (Nat.cast_nonneg n) _) (rpow_third_small_q4z7m n 4 hn (by norm_num))
    (vpos_a4_q4z7m n X hn hX) (huv_a4_q4z7m n X hn hX)

/-- The sixth-root logarithm term of a prime, from below. -/
private lemma head_term_a5_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    ((∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * X ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1))) : ℕ) : ℝ) /
      ((10 ^ 25 : ℕ) : ℝ) ≤ -Real.log (1 - ((n : ℝ)) ^ (-((((5 : ℕ) : ℝ)) / 3))) :=
  neg_log_ge_q4z7m _ (10 ^ 24) (2 * n * X ^ 2 - 10 ^ 24) (Real.rpow_nonneg (Nat.cast_nonneg n) _) (rpow_third_small_q4z7m n 5 hn (by norm_num))
    (vpos_a5_q4z7m n X hn hX) (huv_a5_q4z7m n X hn hX)

/-- The eighth-root logarithm term of a prime, from below. -/
private lemma head_term_a7_q4z7m (n X : ℕ) (hn : 2 ≤ n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3) :
    ((∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * X - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1))) : ℕ) : ℝ) /
      ((10 ^ 25 : ℕ) : ℝ) ≤ -Real.log (1 - ((n : ℝ)) ^ (-((((7 : ℕ) : ℝ)) / 3))) :=
  neg_log_ge_q4z7m _ (10 ^ 12) (2 * n ^ 2 * X - 10 ^ 12) (Real.rpow_nonneg (Nat.cast_nonneg n) _) (rpow_third_small_q4z7m n 7 hn (by norm_num))
    (vpos_a7_q4z7m n X hn hX) (huv_a7_q4z7m n X hn hX)

/-- The quadratic logarithm term of a prime, from below. -/
private lemma head_term_a6_q4z7m (n : ℕ) (hn : 2 ≤ n) :
    ((∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1))) : ℕ) : ℝ) /
      ((10 ^ 25 : ℕ) : ℝ) ≤ -Real.log (1 - ((n : ℝ)) ^ (-((((6 : ℕ) : ℝ)) / 3))) :=
  neg_log_ge_q4z7m _ 1 (2 * n ^ 2 - 1) (Real.rpow_nonneg (Nat.cast_nonneg n) _) (rpow_third_small_q4z7m n 6 hn (by norm_num))
    (vpos_a6_q4z7m n hn) (huv_a6_q4z7m n hn)

/-- The head sum of the logarithm terms at exponent `4 / 3` over the primes below 65536, from below. -/
theorem H_head_lower_a4_q4z7m :
    ((12757282259115864331049489 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.range 65536, (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((4 : ℕ) : ℝ)) / 3)))) else 0) := by
  have hvs0 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ)).sum = 12216348486942088718886075 := by
    decide +kernel
  have hvs1 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))).sum = 465980565248572461158573 := by
    decide +kernel
  have hvs2 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))).sum = 32863172116101168743189 := by
    decide +kernel
  have hvs3 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))).sum = 15027936781610360649402 := by
    decide +kernel
  have hvs4 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))).sum = 9061311357746673467769 := by
    decide +kernel
  have hvs5 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))).sum = 6381409376755267952849 := by
    decide +kernel
  have hvs6 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))).sum = 4787867316509193721174 := by
    decide +kernel
  have hvs7 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))).sum = 3818689252477146127178 := by
    decide +kernel
  have hvs8 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))).sum = 3012820724003340343280 := by
    decide +kernel
  have hsum : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ)).sum = 12757282259115864331049489 := by
    simp only [List.map_append, List.sum_append]
    simp only [hvs0, hvs1, hvs2, hvs3, hvs4, hvs5, hvs6, hvs7, hvs8]
  have key : ∀ n ∈ Finset.range 65536,
      (((if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) else 0 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ)) ≤
        (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((4 : ℕ) : ℝ)) / 3)))) else 0) := by
    intro n _
    by_cases hp : Nat.Prime n
    · simp only [if_pos hp]
      have hn : 2 ≤ n := Nat.Prime.two_le hp
      have hX : n * (10 : ℕ) ^ 36 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ^ 3 :=
        newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by have := Nat.Prime.pos hp; omega))
      exact head_term_a4_q4z7m n _ hn hX
    · simp only [if_neg hp, Nat.cast_zero, zero_div, le_refl]
  have e : (12757282259115864331049489 : ℕ) = ∑ n ∈ Finset.range 65536, (if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) else 0) := by
    have hset : Nat.primesBelow 65536 = (Finset.range 65536).filter Nat.Prime := Nat.primesBelow_eq_filter_range 65536
    rw [← Finset.sum_filter Nat.Prime (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))), ← hset, ← L_toFinset_q4z7m, List.sum_toFinset (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) L_nodup_q4z7m]
    exact hsum.symm
  show ((12757282259115864331049489 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤ _
  rw [e]
  simp only [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum key

/-- The head sum of the logarithm terms at exponent `5 / 3` over the primes below 65536, from below. -/
theorem H_head_lower_a5_q4z7m :
    ((7530023622741908159450399 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.range 65536, (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((5 : ℕ) : ℝ)) / 3)))) else 0) := by
  have hvs0 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ)).sum = 7477005846571897235491296 := by
    decide +kernel
  have hvs1 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))).sum = 50196655113257916825063 := by
    decide +kernel
  have hvs2 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))).sum = 1464225812572389061201 := by
    decide +kernel
  have hvs3 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))).sum = 554184309735373677175 := by
    decide +kernel
  have hvs4 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))).sum = 297384024389332336638 := by
    decide +kernel
  have hvs5 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))).sum = 192391274108165200338 := by
    decide +kernel
  have hvs6 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))).sum = 134861744158159856036 := by
    decide +kernel
  have hvs7 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))).sum = 101626380113010586433 := by
    decide +kernel
  have hvs8 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))).sum = 76447511676576416219 := by
    decide +kernel
  have hsum : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ)).sum = 7530023622741908159450399 := by
    simp only [List.map_append, List.sum_append]
    simp only [hvs0, hvs1, hvs2, hvs3, hvs4, hvs5, hvs6, hvs7, hvs8]
  have key : ∀ n ∈ Finset.range 65536,
      (((if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) else 0 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ)) ≤
        (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((5 : ℕ) : ℝ)) / 3)))) else 0) := by
    intro n _
    by_cases hp : Nat.Prime n
    · simp only [if_pos hp]
      have hn : 2 ≤ n := Nat.Prime.two_le hp
      have hX : n * (10 : ℕ) ^ 36 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ^ 3 :=
        newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by have := Nat.Prime.pos hp; omega))
      exact head_term_a5_q4z7m n _ hn hX
    · simp only [if_neg hp, Nat.cast_zero, zero_div, le_refl]
  have e : (7530023622741908159450399 : ℕ) = ∑ n ∈ Finset.range 65536, (if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) else 0) := by
    have hset : Nat.primesBelow 65536 = (Finset.range 65536).filter Nat.Prime := Nat.primesBelow_eq_filter_range 65536
    rw [← Finset.sum_filter Nat.Prime (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))), ← hset, ← L_toFinset_q4z7m, List.sum_toFinset (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 24) ^ (2 * k + 1) / ((2 * n * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) ^ 2 - 10 ^ 24) ^ (2 * k + 1) * (2 * k + 1)))) L_nodup_q4z7m]
    exact hsum.symm
  show ((7530023622741908159450399 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤ _
  rw [e]
  simp only [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum key

/-- The head sum of the logarithm terms at exponent `6 / 3` over the primes below 65536, from below. -/
theorem H_head_lower_a6_q4z7m :
    ((4976990335306833057660978 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.range 65536, (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((6 : ℕ) : ℝ)) / 3)))) else 0) := by
  have hvs0 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ)).sum = 4971025437866113325533289 := by
    decide +kernel
  have hvs1 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))).sum = 5854886610139283538507 := by
    decide +kernel
  have hvs2 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))).sum = 65527791806944468763 := by
    decide +kernel
  have hvs3 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))).sum = 20467542095769356000 := by
    decide +kernel
  have hvs4 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))).sum = 9767260898678955056 := by
    decide +kernel
  have hvs5 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))).sum = 5803046598435597223 := by
    decide +kernel
  have hvs6 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))).sum = 3799901079264205672 := by
    decide +kernel
  have hvs7 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))).sum = 2705182717475598364 := by
    decide +kernel
  have hvs8 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))).sum = 1940105383880408104 := by
    decide +kernel
  have hsum : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ)).sum = 4976990335306833057660978 := by
    simp only [List.map_append, List.sum_append]
    simp only [hvs0, hvs1, hvs2, hvs3, hvs4, hvs5, hvs6, hvs7, hvs8]
  have key : ∀ n ∈ Finset.range 65536,
      (((if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) else 0 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ)) ≤
        (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((6 : ℕ) : ℝ)) / 3)))) else 0) := by
    intro n _
    by_cases hp : Nat.Prime n
    · simp only [if_pos hp]
      have hn : 2 ≤ n := Nat.Prime.two_le hp
      exact head_term_a6_q4z7m n hn
    · simp only [if_neg hp, Nat.cast_zero, zero_div, le_refl]
  have e : (4976990335306833057660978 : ℕ) = ∑ n ∈ Finset.range 65536, (if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) else 0) := by
    have hset : Nat.primesBelow 65536 = (Finset.range 65536).filter Nat.Prime := Nat.primesBelow_eq_filter_range 65536
    rw [← Finset.sum_filter Nat.Prime (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))), ← hset, ← L_toFinset_q4z7m, List.sum_toFinset (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (1 : ℕ) ^ (2 * k + 1) / ((2 * n ^ 2 - 1) ^ (2 * k + 1) * (2 * k + 1)))) L_nodup_q4z7m]
    exact hsum.symm
  show ((4976990335306833057660978 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤ _
  rw [e]
  simp only [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum key

/-- The head sum of the logarithm terms at exponent `7 / 3` over the primes below 65536, from below. -/
theorem H_head_lower_a7_q4z7m :
    ((3472394723391398267332075 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.range 65536, (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((7 : ℕ) : ℝ)) / 3)))) else 0) := by
  have hvs0 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ)).sum = 3471665183220830841135751 := by
    decide +kernel
  have hvs1 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))).sum = 725113267269750369458 := by
    decide +kernel
  have hvs2 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))).sum = 2945318028296084043 := by
    decide +kernel
  have hvs3 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))).sum = 757060555406587371 := by
    decide +kernel
  have hvs4 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))).sum = 321037212181469448 := by
    decide +kernel
  have hvs5 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))).sum = 175116928291680975 := by
    decide +kernel
  have hvs6 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))).sum = 107100702366821956 := by
    decide +kernel
  have hvs7 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))).sum = 72025221538527265 := by
    decide +kernel
  have hvs8 : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))).sum = 49244649594655808 := by
    decide +kernel
  have hsum : (List.map (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) (((((((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) ++ (((List.range 7940).filter (fun i => decide (Nat.gcd (252 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 252 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (8192 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 8192 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (16384 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 16384 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (24576 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 24576 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (32768 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 32768 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (40960 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 40960 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (49152 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 49152 + i))) ++ (((List.range 8192).filter (fun i => decide (Nat.gcd (57344 + i) 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 1))).map (fun i => 57344 + i))) : List ℕ)).sum = 3472394723391398267332075 := by
    simp only [List.map_append, List.sum_append]
    simp only [hvs0, hvs1, hvs2, hvs3, hvs4, hvs5, hvs6, hvs7, hvs8]
  have key : ∀ n ∈ Finset.range 65536,
      (((if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) else 0 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ)) ≤
        (if Nat.Prime n then -Real.log (1 - ((n : ℝ)) ^ (-(((((7 : ℕ) : ℝ)) / 3)))) else 0) := by
    intro n _
    by_cases hp : Nat.Prime n
    · simp only [if_pos hp]
      have hn : 2 ≤ n := Nat.Prime.two_le hp
      have hX : n * (10 : ℕ) ^ 36 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ^ 3 :=
        newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by have := Nat.Prime.pos hp; omega))
      exact head_term_a7_q4z7m n _ hn hX
    · simp only [if_neg hp, Nat.cast_zero, zero_div, le_refl]
  have e : (3472394723391398267332075 : ℕ) = ∑ n ∈ Finset.range 65536, (if Nat.Prime n then (∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) else 0) := by
    have hset : Nat.primesBelow 65536 = (Finset.range 65536).filter Nat.Prime := Nat.primesBelow_eq_filter_range 65536
    rw [← Finset.sum_filter Nat.Prime (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))), ← hset, ← L_toFinset_q4z7m, List.sum_toFinset (fun (n : ℕ) => ∑ k ∈ Finset.range 15, (10 ^ 25 * 2 * (10 ^ 12) ^ (2 * k + 1) / ((2 * n ^ 2 * (List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 10 ^ 12) ^ (2 * k + 1) * (2 * k + 1)))) L_nodup_q4z7m]
    exact hsum.symm
  show ((3472394723391398267332075 : ℕ) : ℝ) / ((10 ^ 25 : ℕ) : ℝ) ≤ _
  rw [e]
  simp only [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum key



/-! ### Euler tables: enclosures of `n ^ (-a / 3)` and the transformed alternating series -/

/-- The floor of `10 ^ 25 N / D`, over `10 ^ 25`, is at most `N / D`. -/
private lemma floor_scale_le_q4z7m (N D : ℕ) (hD : 0 < D) :
    (((10 ^ 25 * N / D : ℕ) : ℝ)) / ((10 ^ 25 : ℕ) : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
  have hm := Nat.mul_div_le (10 ^ 25 * N) D
  have hz : (0 : ℝ) < ((10 ^ 25 : ℕ) : ℝ) := by norm_num
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [div_le_div_iff₀ hz hD']
  calc (((10 ^ 25 * N / D : ℕ) : ℝ)) * (D : ℝ) = (((D * (10 ^ 25 * N / D) : ℕ) : ℝ)) := by push_cast; ring
    _ ≤ (((10 ^ 25 * N : ℕ) : ℝ)) := by exact_mod_cast hm
    _ = (N : ℝ) * ((10 ^ 25 : ℕ) : ℝ) := by push_cast; ring

/-- `N / D` is at most the ceiling of `10 ^ 25 N / D`, over `10 ^ 25`. -/
private lemma le_ceil_scale_q4z7m (N D : ℕ) (hD : 0 < D) :
    (N : ℝ) / (D : ℝ) ≤ ((((10 ^ 25 * N + D - 1) / D : ℕ) : ℝ)) / ((10 ^ 25 : ℕ) : ℝ) := by
  have hdiv : 10 ^ 25 * N ≤ ((10 ^ 25 * N + D - 1) / D) * D := by
    have hd := Nat.div_add_mod' (10 ^ 25 * N + D - 1) D
    have hm := Nat.mod_lt (10 ^ 25 * N + D - 1) hD
    generalize 10 ^ 25 * N = P at hd hm ⊢
    generalize (P + (D - 1)) / D * D = Z at hd
    omega
  have hz : (0 : ℝ) < ((10 ^ 25 : ℕ) : ℝ) := by norm_num
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [div_le_div_iff₀ hD' hz]
  calc (N : ℝ) * ((10 ^ 25 : ℕ) : ℝ) = (((10 ^ 25 * N : ℕ) : ℝ)) := by push_cast; ring
    _ ≤ (((((10 ^ 25 * N + D - 1) / D) * D : ℕ) : ℝ)) := by exact_mod_cast hdiv
    _ = ((((10 ^ 25 * N + D - 1) / D : ℕ) : ℝ)) * (D : ℝ) := by push_cast; ring

/-- The integer Newton value `X` for `n ≤ 31` has `(X - 1) ^ 3 ≤ n * 10 ^ 36`. -/
private lemma X_lower_31_q4z7m (n : ℕ) (h1 : 1 ≤ n) (h31 : n ≤ 31) :
    ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)) - 1) ^ 3 ≤
      n * 10 ^ 36 := by
  interval_cases n <;> decide +kernel

/-- With the root between `(X - 1) / T` and `X / T`, the power `n ^ (-a / 3)` is between
`T ^ a' / (n ^ q * X ^ a')` and `T ^ a' / (n ^ q * (X - 1) ^ a')`. -/
private lemma rpow_third_bounds_q4z7m (n X a q a' : ℕ) (hn : 0 < n) (hX : n * (10 : ℕ) ^ 36 ≤ X ^ 3)
    (hXl : (X - 1) ^ 3 ≤ n * 10 ^ 36) (hX0 : 0 < X) (ha : a = 3 * q + a') :
    ((10 ^ 12 : ℕ) : ℝ) ^ (a' : ℕ) / (((n ^ (q : ℕ) * X ^ (a' : ℕ) : ℕ) : ℝ)) ≤ ((n : ℝ)) ^ (-((((a : ℕ) : ℝ)) / 3)) ∧
      ((n : ℝ)) ^ (-((((a : ℕ) : ℝ)) / 3)) ≤
        ((10 ^ 12 : ℕ) : ℝ) ^ (a' : ℕ) / (((n ^ (q : ℕ) * (X - 1) ^ (a' : ℕ) : ℕ) : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX0
  have hT : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) := by positivity
  have hXr : ((n : ℝ) ^ (1 / 3 : ℝ)) ≤ (X : ℝ) / ((10 ^ 12 : ℕ) : ℝ) := root_le_q4z7m n X hX
  have hXl' : ((X - 1 : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    apply (div_le_iff₀ hT).mpr
    calc ((X - 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 12 * (n : ℝ) ^ (1 / 3 : ℝ) := sub_one_le_cube_root_q4z7m hXl hX0
      _ = ((10 ^ 12 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by rw [show ((10 ^ 12 : ℕ) : ℝ) = (10 : ℝ) ^ 12 by norm_num]
      _ = (n : ℝ) ^ (1 / 3 : ℝ) * ((10 ^ 12 : ℕ) : ℝ) := mul_comm _ _
  have hXge : (10 : ℕ) ^ 36 ≤ X ^ 3 := by
    calc (10 : ℕ) ^ 36 = 1 * 10 ^ 36 := (one_mul _).symm
      _ ≤ n * 10 ^ 36 := Nat.mul_le_mul_right _ (by omega : 1 ≤ n)
      _ ≤ X ^ 3 := hX
  have hX2 : 2 ≤ X := by
    by_contra h
    have hX1 : X ≤ 1 := by omega
    have hb : (10 : ℕ) ^ 36 ≤ (1 : ℕ) ^ (3 : ℕ) := le_trans hXge (Nat.pow_le_pow_left hX1 3)
    norm_num at hb
  have hX1 : (0 : ℝ) < ((X - 1 : ℕ) : ℝ) := by
    have h2 : (0 : ℕ) < X - 1 := Nat.sub_pos_of_lt (by omega)
    exact_mod_cast h2
  have hxid : ((n : ℝ)) ^ (-((((a : ℕ) : ℝ)) / 3)) = 1 / (((n : ℝ) ^ (q : ℕ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ))) :=
    rpow_third_inv_q4z7m n a q a' hn ha
  rw [hxid]
  have hnz : ((n : ℝ) ^ (q : ℕ)) ≠ 0 := by positivity
  have hXz : ((X : ℝ) ^ (a' : ℕ)) ≠ 0 := by positivity
  have hX1z : (((X - 1 : ℕ) : ℝ) ^ (a' : ℕ)) ≠ 0 := by positivity
  have hTz : (((10 ^ 12 : ℕ) : ℝ) ^ (a' : ℕ)) ≠ 0 := by positivity
  have eL : 1 / (((n : ℝ) ^ (q : ℕ)) * (((X : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (a' : ℕ)) =
      ((10 ^ 12 : ℕ) : ℝ) ^ (a' : ℕ) / (((n ^ (q : ℕ) * X ^ (a' : ℕ) : ℕ) : ℝ)) := by
    rw [div_pow]
    push_cast
    field_simp [hnz, hXz, hTz] <;> ring
  have eU : 1 / (((n : ℝ) ^ (q : ℕ)) * (((X - 1 : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (a' : ℕ)) =
      ((10 ^ 12 : ℕ) : ℝ) ^ (a' : ℕ) / (((n ^ (q : ℕ) * (X - 1) ^ (a' : ℕ) : ℕ) : ℝ)) := by
    rw [div_pow]
    push_cast
    field_simp [hnz, hX1z, hTz] <;> ring
  refine ⟨?_, ?_⟩
  · rw [← eL]
    exact inv_root_ge_q4z7m n X q a' hn hX0 hXr
  · rw [← eU]
    have hden : ((n : ℝ) ^ (q : ℕ)) * (((X - 1 : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) ^ (a' : ℕ) ≤
        (n : ℝ) ^ (q : ℕ) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (a' : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hXl' a') (by positivity)
    exact one_div_le_one_div_of_le (by positivity) hden

/-- The alternating series is at most the Euler table built from rational enclosures. -/
private lemma eta_le_table_q4z7m (s : ℝ) (hs : 1 < s) (K : ℕ) (lb ub : ℕ → ℚ)
    (hlb : ∀ j, j ≤ K → ((lb j : ℚ) : ℝ) ≤ (((j + 1 : ℕ) : ℝ)) ^ (-s))
    (hub : ∀ j, j ≤ K → (((j + 1 : ℕ) : ℝ)) ^ (-s) ≤ ((ub j : ℚ) : ℝ)) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s))) ≤
      ((∑ k ∈ Finset.range (K + 1), (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1),
          (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j)) +
        (1 / (2 : ℚ) ^ K) * (∑ j ∈ Finset.range (K + 1),
          (if Even j then ((K.choose j : ℕ) : ℚ) * ub j else -((K.choose j : ℕ) : ℚ) * lb j)) : ℚ) : ℝ) := by
  have hE := eta_le_q4z7m s hs K
  have hc2 : (((2 : ℚ)) : ℝ) = (2 : ℝ) := by norm_num
  have hDp : ∀ k ∈ Finset.range (K + 1),
      (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-s))) ≤
        ((∑ j ∈ Finset.range (k + 1), (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ) := by
    intro k hk
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-s))) ≤
          (((if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ) := by
      intro j hj
      have hk' : k < K + 1 := Finset.mem_range.mp hk
      have hj' : j < k + 1 := Finset.mem_range.mp hj
      rcases Nat.even_or_odd' j with ⟨m, hm⟩
      rcases hm with hm | hm
      · subst hm
        rw [if_pos ⟨m, by omega⟩, pow_mul]
        have hm1 : ((-1 : ℝ) ^ 2) ^ m = 1 := by rw [show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_pow]
        rw [hm1, one_mul]
        have hcast : (((k.choose (2 * m) : ℕ) : ℝ)) = (((k.choose (2 * m) : ℕ) : ℚ) : ℝ) := by norm_num
        rw [Rat.cast_mul, hcast]
        exact mul_le_mul_of_nonneg_left (hub (2 * m) (by omega)) (Nat.cast_nonneg _)
      · subst hm
        rw [if_neg (by rintro ⟨t, ht⟩; omega), pow_succ, pow_mul]
        have hm1 : ((-1 : ℝ) ^ 2) ^ m = 1 := by rw [show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_pow]
        rw [hm1, one_mul]
        have hcast : (((k.choose (2 * m + 1) : ℕ) : ℝ)) = (((k.choose (2 * m + 1) : ℕ) : ℚ) : ℝ) := by norm_num
        have hneg : (-1 : ℝ) * (((k.choose (2 * m + 1) : ℕ) : ℝ)) * ((((2 * m + 1 + 1 : ℕ) : ℝ)) ^ (-s)) =
            -((((k.choose (2 * m + 1) : ℕ) : ℝ)) * ((((2 * m + 1 + 1 : ℕ) : ℝ)) ^ (-s))) := by ring
        rw [hneg, Rat.cast_mul, Rat.cast_neg, hcast, neg_mul]
        exact neg_le_neg_iff.mpr (mul_le_mul_of_nonneg_left (hlb (2 * m + 1) (by omega)) (Nat.cast_nonneg _))
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Rat.cast_sum]
  have hpowc : ∀ k : ℕ, (((2 : ℚ) ^ (k + 1)) : ℝ) = ((2 : ℝ) ^ (k + 1)) := by
    intro k
    norm_num
  have hcterm : ∀ k ∈ Finset.range (K + 1), (((1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1),
      (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j)) : ℚ) : ℝ) =
      (1 / (2 : ℝ) ^ (k + 1)) * ((∑ j ∈ Finset.range (k + 1),
      (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ) := by
    intro k _
    have h2 : (@Rat.cast ℝ _ ((1 / (2 : ℚ) ^ (k + 1) : ℚ))) = 1 / (2 : ℝ) ^ (k + 1) := by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, hc2]
    rw [Rat.cast_mul, h2]
  have hDpK : (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-s))) ≤
      ((∑ j ∈ Finset.range (K + 1), (if Even j then ((K.choose j : ℕ) : ℚ) * ub j else -((K.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ) :=
    hDp K (Finset.mem_range.mpr (Nat.lt_succ_self K))
  calc (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s))) ≤
      (∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k.choose j : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-s)))) +
        (1 / (2 : ℝ) ^ K) * (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((K.choose j : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-s))) := hE
    _ ≤ (∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) * ((∑ j ∈ Finset.range (k + 1),
        (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ)) +
        (1 / (2 : ℝ) ^ K) * ((∑ j ∈ Finset.range (K + 1),
          (if Even j then ((K.choose j : ℕ) : ℚ) * ub j else -((K.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left (hDp k hk) (by positivity)
        · exact mul_le_mul_of_nonneg_left hDpK (by positivity)
    _ = (((∑ k ∈ Finset.range (K + 1), (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1),
          (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j)) +
        (1 / (2 : ℚ) ^ K) * (∑ j ∈ Finset.range (K + 1),
          (if Even j then ((K.choose j : ℕ) : ℚ) * ub j else -((K.choose j : ℕ) : ℚ) * lb j)) : ℚ) : ℝ)) := by
        rw [Rat.cast_add]
        have e1 : (((∑ k ∈ Finset.range (K + 1), (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1),
          (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j))) : ℚ) : ℝ) =
            ∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) * ((∑ j ∈ Finset.range (k + 1),
            (if Even j then ((k.choose j : ℕ) : ℚ) * ub j else -((k.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ) := by
          rw [Rat.cast_sum]
          exact Finset.sum_congr rfl (fun k hk => hcterm k hk)
        have e2 : ((((1 / (2 : ℚ) ^ K)) * (∑ j ∈ Finset.range (K + 1),
          (if Even j then ((K.choose j : ℕ) : ℚ) * ub j else -((K.choose j : ℕ) : ℚ) * lb j)) : ℚ) : ℝ) =
            (1 / (2 : ℝ) ^ K) * ((∑ j ∈ Finset.range (K + 1),
            (if Even j then ((K.choose j : ℕ) : ℚ) * ub j else -((K.choose j : ℕ) : ℚ) * lb j) : ℚ) : ℝ) := by
          rw [Rat.cast_mul]
          have h2 : (@Rat.cast ℝ _ ((1 / (2 : ℚ) ^ K : ℚ))) = 1 / (2 : ℝ) ^ K := by
            rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, hc2]
          rw [h2]
        rw [e1, e2]

/-- The full series over `n` is summable. -/
private lemma zeta_summable_q4z7m (s : ℝ) (hs : 1 < s) : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ s) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    rw [Real.summable_nat_rpow]
    linarith
  refine Summable.congr h ?_
  intro n
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow (show s ≠ 0 by linarith), Real.zero_rpow (show -s ≠ 0 by linarith)]
  · exact (inv_pow_eq_q4z7m s (by omega : 1 ≤ n)).symm

/-- The shifted series equals the full series over `n`. -/
private lemma zeta_shift_q4z7m (s : ℝ) (hs : 1 < s) : (∑' i : ℕ, (((i + 1 : ℕ) : ℝ) ^ (-s))) = (∑' i : ℕ, ((i : ℝ)⁻¹) ^ s) := by
  have hsum := zeta_summable_q4z7m s hs
  have h1 := Summable.sum_add_tsum_nat_add (f := fun n : ℕ => ((n : ℝ)⁻¹) ^ s) 1 hsum
  have f0 : (((0 : ℕ) : ℝ)⁻¹) ^ s = 0 := by
    have hs0 : s ≠ 0 := by linarith
    have h0 : ((0 : ℕ) : ℝ)⁻¹ = 0 := by norm_num
    rw [h0, Real.zero_rpow hs0]
  have hs : (∑ i ∈ Finset.range 1, (fun n : ℕ => ((n : ℝ)⁻¹) ^ s) i) = 0 := by
    simp only [Finset.sum_range_one]
    exact f0
  rw [hs, zero_add] at h1
  rw [← h1]
  apply tsum_congr
  intro m
  exact (inv_pow_eq_q4z7m s (by omega : 1 ≤ m + 1)).symm

/-- From the alternating series bound: the full series is at most the rational quotient. -/
private lemma zeta_le_of_eta_q4z7m (s : ℝ) (hs : 1 < s) (E d Q : ℚ) (hd : ((d : ℚ) : ℝ) ≤ 1 - 2 ^ (1 - s))
    (heta : (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s))) ≤ ((E : ℚ) : ℝ))
    (hQ : (E / d : ℚ) = Q) (hdpos : 0 < d) :
    (∑' n : ℕ, ((n : ℝ)⁻¹) ^ s) ≤ ((Q : ℝ)) := by
  have hS0 : (0 : ℝ) ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s)) := by
    apply tsum_nonneg
    intro n
    positivity
  have heta' : (1 - 2 ^ (1 - s)) * (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s))) = ∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s)) :=
    eta_eq_q4z7m s hs
  have hd' : (0 : ℝ) ≤ ((d : ℚ) : ℝ) := by exact_mod_cast hdpos.le
  have hstep : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s))) * ((d : ℚ) : ℝ) ≤ ((E : ℚ) : ℝ) := by
    calc (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s))) * ((d : ℚ) : ℝ) ≤
        (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s))) * (1 - 2 ^ (1 - s)) := mul_le_mul_of_nonneg_left hd hS0
      _ = ∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-s)) := by rw [mul_comm]; exact heta'
      _ ≤ _ := heta
  have hq : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s))) ≤ ((E : ℚ) : ℝ) / ((d : ℚ) : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hdpos : (0 : ℝ) < ((d : ℚ) : ℝ))).mpr hstep
  calc (∑' n : ℕ, ((n : ℝ)⁻¹) ^ s) = (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s))) := (zeta_shift_q4z7m s hs).symm
    _ ≤ ((E : ℚ) : ℝ) / ((d : ℚ) : ℝ) := hq
    _ = (((E / d : ℚ)) : ℝ) := by rw [Rat.cast_div]
    _ = _ := by rw [hQ]


/-- Casting a rational power. -/
private lemma rat_cast_pow_q4z7m (q : ℚ) (a : ℕ) : ((q : ℝ) ^ (a : ℕ)) = (((q ^ (a : ℕ) : ℚ)) : ℝ) := by
  induction a with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Rat.cast_mul, ih]

/-- The full series over `n` is positive. -/
private lemma zeta_pos_q4z7m (s : ℝ) (hs : 1 < s) : (0 : ℝ) < ∑' n : ℕ, ((n : ℝ)⁻¹) ^ s := by
  have hs' := zeta_summable_q4z7m s hs
  have h2 : ∑ n ∈ Finset.range 2, ((n : ℝ)⁻¹) ^ s ≤ ∑' n : ℕ, ((n : ℝ)⁻¹) ^ s :=
    sum_le_hasSum (Finset.range 2) (fun n _ => by positivity) hs'.hasSum
  have h3 : ∑ n ∈ Finset.range 2, ((n : ℝ)⁻¹) ^ s = 1 := by
    simp [Finset.sum_range_succ, Finset.sum_range_one, Real.zero_rpow (show s ≠ 0 by linarith), inv_pow_eq_q4z7m s (by norm_num : 1 ≤ 1)]
  rw [h3] at h2
  linarith

/-- The logarithm of the full series is at most a rational, given the series and log bounds. -/
private lemma zeta_log_le_q4z7m (s : ℝ) (hs : 1 < s) (Q Z : ℚ) (hζ : (∑' n : ℕ, ((n : ℝ)⁻¹) ^ s) ≤ ((Q : ℚ) : ℝ))
    (hlog : Real.log ((Q : ℚ) : ℝ) ≤ ((Z : ℚ) : ℝ)) : Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ s) ≤ ((Z : ℚ) : ℝ) :=
  (Real.log_le_log (zeta_pos_q4z7m s hs) hζ).trans hlog

/-- The logarithm of a rational in `(1, 2]` is at most its atanh series plus the tail term. -/
private lemma log_rat_le_q4z7m (q Z : ℚ) (hq1 : (1 : ℚ) < q) (hq2 : q ≤ 2)
    (hZ : ((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((q - 1) / (q + 1) : ℚ)) ^ (2 * k + 1)) +
      2 * (((q - 1) / (q + 1) : ℚ)) ^ 33 / (1 - (((q - 1) / (q + 1) : ℚ)) ^ 2)) ≤ Z) :
    Real.log ((q : ℚ) : ℝ) ≤ ((Z : ℚ) : ℝ) := by
  have hz0 : (0 : ℝ) ≤ ((q - 1) / (q + 1) : ℝ) := by
    have h : (0 : ℚ) ≤ (q - 1) / (q + 1) := div_nonneg (sub_nonneg.mpr hq1.le) (by positivity)
    exact_mod_cast h
  have hz1 : ((q - 1) / (q + 1) : ℝ) ≤ 1 / 3 := by
    have h : (q - 1) / (q + 1) ≤ (1 : ℚ) / 3 := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < q + 1)]
      nlinarith
    have h' : (((q - 1) / (q + 1) : ℝ)) ≤ ((((1 : ℚ) / 3 : ℚ) : ℝ)) := by exact_mod_cast h
    have e : ((((1 : ℚ) / 3 : ℚ) : ℝ)) = (1 / 3 : ℝ) := by norm_num
    rw [e] at h'
    exact h'
  have hlo := (atanh_bounds_f7q4z7m ((q - 1) / (q + 1) : ℝ) hz0 hz1 16).2
  have hlog : Real.log (1 + (q - 1) / (q + 1) : ℝ) - Real.log (1 - (q - 1) / (q + 1) : ℝ) =
      Real.log ((q : ℚ) : ℝ) := by
    have e1 : (1 : ℝ) + ((q - 1) / (q + 1) : ℝ) = 2 * (q : ℝ) / ((q : ℝ) + 1) := by field_simp; ring
    have e2 : (1 : ℝ) - ((q - 1) / (q + 1) : ℝ) = 2 / ((q : ℝ) + 1) := by field_simp; ring
    rw [e1, e2, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have hl2 : Real.log (2 / ((q : ℝ) + 1)) = Real.log 2 - Real.log ((q : ℝ) + 1) :=
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (q : ℝ) + 1 ≠ 0)
    rw [hl2]
    ring
  rw [hlog] at hlo
  have hterm : ∀ k ∈ Finset.range 16,
      (@Rat.cast ℝ _ ((1 : ℚ) / (2 * k + 1) * (((q - 1) / (q + 1) : ℚ)) ^ (2 * k + 1))) =
        (1 / (2 * (k : ℝ) + 1)) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * k + 1) := by
    intro k _
    push_cast <;> ring
  have hS : (((∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((q - 1) / (q + 1) : ℚ)) ^ (2 * k + 1) : ℚ)) : ℝ) =
      ∑ k ∈ Finset.range 16, (1 / (2 * (k : ℝ) + 1)) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * k + 1) := by
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl hterm
  have hE : (@Rat.cast ℝ _ (((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((q - 1) / (q + 1) : ℚ)) ^ (2 * k + 1)) +
      2 * (((q - 1) / (q + 1) : ℚ)) ^ 33 / (1 - (((q - 1) / (q + 1) : ℚ)) ^ 2) : ℚ))) =
      (2 : ℝ) * (∑ k ∈ Finset.range 16, (1 / (2 * (k : ℝ) + 1)) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * k + 1)) +
        (2 : ℝ) * (((q - 1) / (q + 1) : ℝ)) ^ 33 * (1 - ((q - 1) / (q + 1) : ℝ) ^ 2)⁻¹ := by
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_add,
      Rat.cast_one, Rat.cast_ofNat, hS]
    rw [div_eq_mul_inv ((2 : ℝ) * ((q - 1) / (q + 1) : ℝ) ^ 33) (1 - ((q - 1) / (q + 1) : ℝ) ^ 2)] <;> ring
  have h33 : (33 : ℕ) = 2 * 16 + 1 := by norm_num
  rw [h33] at hE
  have hsum2 : ∑ k ∈ Finset.range 16, ((2 : ℝ) * ((1 / (2 * (k : ℝ) + 1)) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * k + 1))) =
      ∑ k ∈ Finset.range 16, ((2 : ℝ) * (1 / (2 * (k : ℝ) + 1))) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * k + 1) :=
    Finset.sum_congr rfl (fun k _ => by ring)
  have hgoal : (∑ k ∈ Finset.range 16, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * k + 1)) +
        2 * (((q - 1) / (q + 1) : ℝ)) ^ (2 * 16 + 1) * (1 - ((q - 1) / (q + 1) : ℝ) ^ 2)⁻¹ =
      (2 : ℝ) * (∑ k ∈ Finset.range 16, (1 / (2 * (k : ℝ) + 1)) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * k + 1)) +
        (2 : ℝ) * (((q - 1) / (q + 1) : ℝ)) ^ (2 * 16 + 1) * (1 - ((q - 1) / (q + 1) : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum (Finset.range 16) (fun k => (1 / (2 * (k : ℝ) + 1)) * ((q - 1) / (q + 1) : ℝ) ^ (2 * k + 1)) (2 : ℝ)]
    rw [← hsum2] <;> ring
  refine hlo.trans (le_trans (le_of_eq (hgoal.trans hE.symm)) ?_)
  exact_mod_cast hZ

/-- `2 ^ (-a/3)` is at most `(T / (X₂ - 1)) ^ a`. -/
private lemma two_pow_neg_le_q4z7m (X₂ : ℕ) (a : ℕ) (hX : 2 * (10 : ℕ) ^ 36 ≤ X₂ ^ 3)
    (hXl : (X₂ - 1) ^ 3 < 2 * (10 : ℕ) ^ 36) :
    (2 : ℝ) ^ (-((((a : ℕ) : ℝ)) / 3)) ≤ ((((10 ^ 12 : ℕ) : ℝ)) / (((X₂ - 1 : ℕ) : ℝ))) ^ (a : ℕ) := by
  have hgt : (10 ^ 12 : ℕ) < X₂ := X_gt_q4z7m 2 X₂ (by norm_num) hX
  have hX21 : (0 : ℝ) < ((X₂ - 1 : ℕ) : ℝ) := by
    have : (0 : ℕ) < X₂ - 1 := Nat.sub_pos_of_lt (by omega)
    exact_mod_cast this
  have hX2n : (0 : ℕ) < X₂ := Nat.pos_of_ne_zero (fun h => by simp [h] at hgt)
  have hX20 : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast hX2n
  have hT : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) := by positivity
  have hpr : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hr : (((X₂ - 1 : ℕ) : ℝ)) / ((10 ^ 12 : ℕ) : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    apply (div_lt_iff₀ hT).mpr
    rw [show ((10 ^ 12 : ℕ) : ℝ) = (10 : ℝ) ^ 12 by norm_num,
      mul_comm ((2 : ℝ) ^ (1 / 3 : ℝ)) ((10 : ℝ) ^ 12)]
    exact sub_one_lt_cube_root_q4z7m (K := 12) hXl hX2n
  have hy : (0 : ℝ) < ((10 ^ 12 : ℕ) : ℝ) / ((X₂ - 1 : ℕ) : ℝ) := div_pos hT hX21
  have h1 : ((10 ^ 12 : ℕ) : ℝ) / ((X₂ - 1 : ℕ) : ℝ) * (((X₂ - 1 : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) = 1 := by
    field_simp [ne_of_gt hT, ne_of_gt hX21] <;> ring
  have hw : 1 < ((10 ^ 12 : ℕ) : ℝ) / ((X₂ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    calc 1 = ((10 ^ 12 : ℕ) : ℝ) / ((X₂ - 1 : ℕ) : ℝ) * (((X₂ - 1 : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) := h1.symm
      _ < ((10 ^ 12 : ℕ) : ℝ) / ((X₂ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) := mul_lt_mul_of_pos_left hr hy
  have hinv : 1 / (2 : ℝ) ^ (1 / 3 : ℝ) ≤ ((10 ^ 12 : ℕ) : ℝ) / ((X₂ - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpr]
    linarith
  have e1 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (a : ℕ) = (2 : ℝ) ^ (((a : ℕ) : ℝ) / 3) := by
    rw [show (((a : ℕ) : ℝ) / 3 : ℝ) = (1 / 3 : ℝ) * ((a : ℕ) : ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have e2 : (2 : ℝ) ^ (-((((a : ℕ) : ℝ)) / 3)) = ((2 : ℝ) ^ (((a : ℕ) : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  have hinv' : ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ ((10 ^ 12 : ℕ) : ℝ) / ((X₂ - 1 : ℕ) : ℝ) := by
    rw [← one_div ((2 : ℝ) ^ (1 / 3 : ℝ))]
    exact hinv
  calc (2 : ℝ) ^ (-((((a : ℕ) : ℝ)) / 3)) = (((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (a : ℕ))⁻¹ := by rw [e2, ← e1]
    _ = (((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹) ^ (a : ℕ) := by rw [← inv_pow]
    _ ≤ ((((10 ^ 12 : ℕ) : ℝ)) / (((X₂ - 1 : ℕ) : ℝ))) ^ (a : ℕ) :=
      pow_le_pow_left₀ (by positivity) hinv' a


/-! ### Euler tables, zeta bounds and logarithm bounds for the four exponents -/
/-- The Newton integer for 2, both sides. -/
private lemma X_two_facts_q4z7m : 2 * (10 : ℕ) ^ 36 ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)))) ^ 3 ∧ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1))) - 1) ^ 3 < 2 * (10 : ℕ) ^ 36 := by
  refine ⟨newton_fold_cube_q4z7m (2 * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (2 * 10 ^ 36) (by positivity)), ?_⟩
  decide +kernel
/-- The enclosure of `n ^ (-4/3)` for `1 ≤ n ≤ 31`. -/
private lemma enc_a4_q4z7m (n : ℕ) (h1 : 1 ≤ n) (h31 : n ≤ 31) :
    (@Rat.cast ℝ _ ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / (n * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))) ≤ ((n : ℝ)) ^ (-(((4 : ℕ) : ℝ) / 3)) ∧
      ((n : ℝ)) ^ (-(((4 : ℕ) : ℝ) / 3)) ≤ (@Rat.cast ℝ _ ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + n * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) - 1) - 1) / (n * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25)))) := by
  have hn0 : 0 < n := by omega
  have hX : n * (10 : ℕ) ^ 36 ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 :=
    newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by positivity))
  have hXl : (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1) ^ 3 ≤ n * 10 ^ 36 := X_lower_31_q4z7m n h1 h31
  have hX2 : 2 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by
    by_contra h
    have hX1 : ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ≤ 1 := by omega
    have hb : (10 : ℕ) ^ 36 ≤ (1 : ℕ) ^ (3 : ℕ) := by
      calc (10 : ℕ) ^ 36 = 1 * 10 ^ 36 := (one_mul _).symm
        _ ≤ n * 10 ^ 36 := Nat.mul_le_mul_right _ h1
        _ ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 := hX
        _ ≤ 1 ^ 3 := Nat.pow_le_pow_left hX1 3
    norm_num at hb
  have hX0 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by omega
  have hn : 0 < n := by omega
  have hX1 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1 := by omega
  have hb := rpow_third_bounds_q4z7m n ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) 4 1 1 (by omega) hX hXl hX0 (by norm_num)
  constructor
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hf := floor_scale_le_q4z7m (10 ^ 12) (n * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) (by positivity)
    exact hf.trans (by simpa only [pow_one] using hb.1)
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hc := le_ceil_scale_q4z7m (10 ^ 12) (n * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1)) (by positivity)
    refine le_trans ?_ hc
    simpa only [pow_one] using hb.2
/-- The Euler table at exponent `4 / 3`. -/
theorem euler_table_a4_q4z7m :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)))) ≤ (@Rat.cast ℝ _ (((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))))) := by
  apply eta_le_table_q4z7m ((((4 : ℕ) : ℝ)) / 3) (by norm_num) 30 (fun j => (@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25))) (fun j => (@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25)))
  · intro j hj
    exact (enc_a4_q4z7m (j + 1) (by omega) (by omega)).1
  · intro j hj
    exact (enc_a4_q4z7m (j + 1) (by omega) (by omega)).2
/-- The Euler table equals a short rational. -/
theorem euler_table_value_a4_q4z7m : ((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))) = (15953045360651505294763577593130221 / 21474836480000000000000000000000000 : ℚ) := by
  decide +kernel
/-- The quotient bound: the full series at `4/3` is at most `Q`. -/
theorem zeta_le_a4_q4z7m : (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((4 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 697720255515914765166530349926571533231627363733607546880000000000000000000000000 : ℚ))) := by
  have hd : (@Rat.cast ℝ _ ((32490131236422563212296476118572593351436190481 / 157490131236422563212296476118572593351436190481 : ℚ))) ≤ 1 - (2 : ℝ) ^ (1 - ((4 : ℕ) : ℝ) / 3) := by
    have h2 := two_pow_neg_le_q4z7m ((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1))) 4 (X_two_facts_q4z7m).1 (X_two_facts_q4z7m).2
    have e1 : (1 : ℝ) - (2 : ℝ) ^ (1 - ((4 : ℕ) : ℝ) / 3) = 1 - 2 * (2 : ℝ) ^ (-((((4 : ℕ) : ℝ)) / 3)) := by
      have hs : (1 : ℝ) - ((4 : ℕ) : ℝ) / 3 = 1 + (-((((4 : ℕ) : ℝ)) / 3)) := by ring
      rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hq : (32490131236422563212296476118572593351436190481 / 157490131236422563212296476118572593351436190481 : ℚ) = (1 - 2 * (((((10 ^ 12 : ℕ) : ℚ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℚ))) ^ (4 : ℕ)) : ℚ) := by decide +kernel
    have e2 : (@Rat.cast ℝ _ ((32490131236422563212296476118572593351436190481 / 157490131236422563212296476118572593351436190481 : ℚ))) = 1 - 2 * (((((10 ^ 12 : ℕ) : ℝ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℝ))) ^ (4 : ℕ)) := by
      rw [hq]
      push_cast
      ring
    rw [e1, e2]
    linarith
  have hQ : ((15953045360651505294763577593130221 / 21474836480000000000000000000000000 : ℚ) / (32490131236422563212296476118572593351436190481 / 157490131236422563212296476118572593351436190481 : ℚ) : ℚ) = (2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 697720255515914765166530349926571533231627363733607546880000000000000000000000000 : ℚ) := by decide +kernel
  have heta := euler_table_value_a4_q4z7m ▸ euler_table_a4_q4z7m
  exact zeta_le_of_eta_q4z7m ((((4 : ℕ) : ℝ)) / 3) (by norm_num) (15953045360651505294763577593130221 / 21474836480000000000000000000000000 : ℚ) (32490131236422563212296476118572593351436190481 / 157490131236422563212296476118572593351436190481 : ℚ) (2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 697720255515914765166530349926571533231627363733607546880000000000000000000000000 : ℚ) hd heta hQ (by decide +kernel)
/-- The atanh upper bound at `4/3` is at most the rational `Z`. -/
theorem atanh_bound_a4_q4z7m : (((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) - 1) / (((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ (2 * k + 1)) + 2 * (((((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) - 1) / (((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 33 / (1 - (((((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) - 1) / (((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 2)) + (6931471805599454 / 10 ^ 16 : ℚ)) ≤ (32029857445719085301 / 25000000000000000000 : ℚ) := by
  decide +kernel
/-- The logarithm of the full series at `4/3` is at most `Z`. -/
theorem zeta_log_le_a4_q4z7m : Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((4 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((32029857445719085301 / 25000000000000000000 : ℚ))) := by
  refine zeta_log_le_q4z7m ((((4 : ℕ) : ℝ)) / 3) (by norm_num) (2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 697720255515914765166530349926571533231627363733607546880000000000000000000000000 : ℚ) (32029857445719085301 / 25000000000000000000 : ℚ) (zeta_le_a4_q4z7m) ?_
  have hq : (2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 697720255515914765166530349926571533231627363733607546880000000000000000000000000 : ℚ) = (2 : ℚ) * (2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ) := by decide +kernel
  have hlog : Real.log (@Rat.cast ℝ _ ((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 697720255515914765166530349926571533231627363733607546880000000000000000000000000 : ℚ))) = Real.log 2 + Real.log (@Rat.cast ℝ _ ((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ))) := by
    rw [hq, Rat.cast_mul]
    have hc2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [hc2]
    exact Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (@Rat.cast ℝ _ ((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ))) ≠ 0)
  rw [hlog]
  refine le_trans (add_le_add_left (log_two_bounds16_f7q4z7m).2 _) ?_
  have hZ : ((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) - 1) / (((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ (2 * k + 1)) + 2 * (((((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) - 1) / (((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 33 / (1 - (((((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) - 1) / (((2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 2)) ≤ (32029857445719085301 / 25000000000000000000 - 6931471805599454 / 10 ^ 16 : ℚ) := by
    have := atanh_bound_a4_q4z7m
    linarith
  have h1 := log_rat_le_q4z7m (2512447207469607689426772994192876297405364458021833201605257997513388864393626301 / 1395440511031829530333060699853143066463254727467215093760000000000000000000000000 : ℚ) (32029857445719085301 / 25000000000000000000 - 6931471805599454 / 10 ^ 16 : ℚ) (by decide +kernel) (by decide +kernel) hZ
  have hc : (@Rat.cast ℝ _ ((32029857445719085301 / 25000000000000000000 - 6931471805599454 / 10 ^ 16 : ℚ))) + (@Rat.cast ℝ _ ((6931471805599454 / 10 ^ 16 : ℚ))) = (@Rat.cast ℝ _ ((32029857445719085301 / 25000000000000000000 : ℚ))) := by
    rw [← Rat.cast_add]
    congr 1
    ring
  linarith

/-- The enclosure of `n ^ (-5/3)` for `1 ≤ n ≤ 31`. -/
private lemma enc_a5_q4z7m (n : ℕ) (h1 : 1 ≤ n) (h31 : n ≤ 31) :
    (@Rat.cast ℝ _ ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 24 / (n * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25)))) ≤ ((n : ℝ)) ^ (-(((5 : ℕ) : ℝ) / 3)) ∧
      ((n : ℝ)) ^ (-(((5 : ℕ) : ℝ) / 3)) ≤ (@Rat.cast ℝ _ ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 24 + n * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) - 1) ^ 2 - 1) / (n * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) - 1) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25)))) := by
  have hn0 : 0 < n := by omega
  have hX : n * (10 : ℕ) ^ 36 ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 :=
    newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by positivity))
  have hXl : (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1) ^ 3 ≤ n * 10 ^ 36 := X_lower_31_q4z7m n h1 h31
  have hX2 : 2 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by
    by_contra h
    have hX1 : ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ≤ 1 := by omega
    have hb : (10 : ℕ) ^ 36 ≤ (1 : ℕ) ^ (3 : ℕ) := by
      calc (10 : ℕ) ^ 36 = 1 * 10 ^ 36 := (one_mul _).symm
        _ ≤ n * 10 ^ 36 := Nat.mul_le_mul_right _ h1
        _ ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 := hX
        _ ≤ 1 ^ 3 := Nat.pow_le_pow_left hX1 3
    norm_num at hb
  have hX0 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by omega
  have hn : 0 < n := by omega
  have hX1 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1 := by omega
  have hb := rpow_third_bounds_q4z7m n ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) 5 1 2 (by omega) hX hXl hX0 (by norm_num)
  constructor
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hf := floor_scale_le_q4z7m (10 ^ 24) (n * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 2) (by positivity)
    have e : ((10 ^ 12 : ℕ) : ℝ) ^ 2 = ((10 ^ 24 : ℕ) : ℝ) := by rw [← Nat.cast_pow, ← pow_mul]
    rw [pow_one] at hb
    rw [e] at hb
    exact hf.trans hb.1
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hc := le_ceil_scale_q4z7m (10 ^ 24) (n * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1)) ^ 2) (by positivity)
    have e : ((10 ^ 12 : ℕ) : ℝ) ^ 2 = ((10 ^ 24 : ℕ) : ℝ) := by rw [← Nat.cast_pow, ← pow_mul]
    rw [pow_one] at hb
    rw [e] at hb
    exact hb.2.trans hc
/-- The Euler table at exponent `5 / 3`. -/
theorem euler_table_a5_q4z7m :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)))) ≤ (@Rat.cast ℝ _ (((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 24 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2 - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 24 / ((j + 1) * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 24 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2 - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 24 / ((j + 1) * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25)))))))) := by
  apply eta_le_table_q4z7m ((((5 : ℕ) : ℝ)) / 3) (by norm_num) 30 (fun j => (@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 24 / ((j + 1) * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25))) (fun j => (@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 24 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2 - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25)))
  · intro j hj
    exact (enc_a5_q4z7m (j + 1) (by omega) (by omega)).1
  · intro j hj
    exact (enc_a5_q4z7m (j + 1) (by omega) (by omega)).2
/-- The Euler table equals a short rational. -/
theorem euler_table_value_a5_q4z7m : ((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 24 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2 - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 24 / ((j + 1) * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 24 + (j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2 - 1) / ((j + 1) * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 24 / ((j + 1) * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) ^ 2)))) / (@Nat.cast ℚ _ (10 ^ 25)))))) = (16874654306039345493426129538159697 / 21474836480000000000000000000000000 : ℚ) := by
  decide +kernel
/-- The quotient bound: the full series at `5/3` is at most `Q`. -/
theorem zeta_le_a5_q4z7m : (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((5 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 788396346192433846097215689114350605978542629400713120098605712015360000000000000000000000000 : ℚ))) := by
  have hd : (@Rat.cast ℝ _ ((36712565747668680087533578701054239923997904611784644429507 / 99212565747668680087533578701054239923997904611784644429507 : ℚ))) ≤ 1 - (2 : ℝ) ^ (1 - ((5 : ℕ) : ℝ) / 3) := by
    have h2 := two_pow_neg_le_q4z7m ((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1))) 5 (X_two_facts_q4z7m).1 (X_two_facts_q4z7m).2
    have e1 : (1 : ℝ) - (2 : ℝ) ^ (1 - ((5 : ℕ) : ℝ) / 3) = 1 - 2 * (2 : ℝ) ^ (-((((5 : ℕ) : ℝ)) / 3)) := by
      have hs : (1 : ℝ) - ((5 : ℕ) : ℝ) / 3 = 1 + (-((((5 : ℕ) : ℝ)) / 3)) := by ring
      rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hq : (36712565747668680087533578701054239923997904611784644429507 / 99212565747668680087533578701054239923997904611784644429507 : ℚ) = (1 - 2 * (((((10 ^ 12 : ℕ) : ℚ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℚ))) ^ (5 : ℕ)) : ℚ) := by decide +kernel
    have e2 : (@Rat.cast ℝ _ ((36712565747668680087533578701054239923997904611784644429507 / 99212565747668680087533578701054239923997904611784644429507 : ℚ))) = 1 - 2 * (((((10 ^ 12 : ℕ) : ℝ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℝ))) ^ (5 : ℕ)) := by
      rw [hq]
      push_cast
      ring
    rw [e1, e2]
    linarith
  have hQ : ((16874654306039345493426129538159697 / 21474836480000000000000000000000000 : ℚ) / (36712565747668680087533578701054239923997904611784644429507 / 99212565747668680087533578701054239923997904611784644429507 : ℚ) : ℚ) = (1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 788396346192433846097215689114350605978542629400713120098605712015360000000000000000000000000 : ℚ) := by decide +kernel
  have heta := euler_table_value_a5_q4z7m ▸ euler_table_a5_q4z7m
  exact zeta_le_of_eta_q4z7m ((((5 : ℕ) : ℝ)) / 3) (by norm_num) (16874654306039345493426129538159697 / 21474836480000000000000000000000000 : ℚ) (36712565747668680087533578701054239923997904611784644429507 / 99212565747668680087533578701054239923997904611784644429507 : ℚ) (1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 788396346192433846097215689114350605978542629400713120098605712015360000000000000000000000000 : ℚ) hd heta hQ (by decide +kernel)
/-- The atanh upper bound at `5/3` is at most the rational `Z`. -/
theorem atanh_bound_a5_q4z7m : (((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) - 1) / (((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ (2 * k + 1)) + 2 * (((((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) - 1) / (((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 33 / (1 - (((((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) - 1) / (((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 2)) + (6931471805599454 / 10 ^ 16 : ℚ)) ≤ (18826912182104977503 / 25000000000000000000 : ℚ) := by
  decide +kernel
/-- The logarithm of the full series at `5/3` is at most `Z`. -/
theorem zeta_log_le_a5_q4z7m : Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((5 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((18826912182104977503 / 25000000000000000000 : ℚ))) := by
  refine zeta_log_le_q4z7m ((((5 : ℕ) : ℝ)) / 3) (by norm_num) (1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 788396346192433846097215689114350605978542629400713120098605712015360000000000000000000000000 : ℚ) (18826912182104977503 / 25000000000000000000 : ℚ) (zeta_le_a5_q4z7m) ?_
  have hq : (1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 788396346192433846097215689114350605978542629400713120098605712015360000000000000000000000000 : ℚ) = (2 : ℚ) * (1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ) := by decide +kernel
  have hlog : Real.log (@Rat.cast ℝ _ ((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 788396346192433846097215689114350605978542629400713120098605712015360000000000000000000000000 : ℚ))) = Real.log 2 + Real.log (@Rat.cast ℝ _ ((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ))) := by
    rw [hq, Rat.cast_mul]
    have hc2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [hc2]
    exact Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (@Rat.cast ℝ _ ((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ))) ≠ 0)
  rw [hlog]
  refine le_trans (add_le_add_left (log_two_bounds16_f7q4z7m).2 _) ?_
  have hZ : ((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) - 1) / (((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ (2 * k + 1)) + 2 * (((((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) - 1) / (((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 33 / (1 - (((((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) - 1) / (((1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 2)) ≤ (18826912182104977503 / 25000000000000000000 - 6931471805599454 / 10 ^ 16 : ℚ) := by
    have := atanh_bound_a5_q4z7m
    linarith
  have h1 := log_rat_le_q4z7m (1674177749807108969253849303387730736616071561137084721844553492610381209920979263839224979379 / 1576792692384867692194431378228701211957085258801426240197211424030720000000000000000000000000 : ℚ) (18826912182104977503 / 25000000000000000000 - 6931471805599454 / 10 ^ 16 : ℚ) (by decide +kernel) (by decide +kernel) hZ
  have hc : (@Rat.cast ℝ _ ((18826912182104977503 / 25000000000000000000 - 6931471805599454 / 10 ^ 16 : ℚ))) + (@Rat.cast ℝ _ ((6931471805599454 / 10 ^ 16 : ℚ))) = (@Rat.cast ℝ _ ((18826912182104977503 / 25000000000000000000 : ℚ))) := by
    rw [← Rat.cast_add]
    congr 1
    ring
  linarith

/-- The enclosure of `n ^ (-6/3)` for `1 ≤ n ≤ 31`. -/
private lemma enc_a6_q4z7m (n : ℕ) (h1 : 1 ≤ n) (h31 : n ≤ 31) :
    (@Rat.cast ℝ _ ((@Nat.cast ℚ _ ((10 ^ 25 / n ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25)))) ≤ ((n : ℝ)) ^ (-(((6 : ℕ) : ℝ) / 3)) ∧
      ((n : ℝ)) ^ (-(((6 : ℕ) : ℝ) / 3)) ≤ (@Rat.cast ℝ _ ((@Nat.cast ℚ _ (((10 ^ 25 + n ^ 2 - 1) / n ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25)))) := by
  have hn0 : 0 < n := by omega
  have hX : n * (10 : ℕ) ^ 36 ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 :=
    newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by positivity))
  have hXl : (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1) ^ 3 ≤ n * 10 ^ 36 := X_lower_31_q4z7m n h1 h31
  have hX2 : 2 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by
    by_contra h
    have hX1 : ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ≤ 1 := by omega
    have hb : (10 : ℕ) ^ 36 ≤ (1 : ℕ) ^ (3 : ℕ) := by
      calc (10 : ℕ) ^ 36 = 1 * 10 ^ 36 := (one_mul _).symm
        _ ≤ n * 10 ^ 36 := Nat.mul_le_mul_right _ h1
        _ ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 := hX
        _ ≤ 1 ^ 3 := Nat.pow_le_pow_left hX1 3
    norm_num at hb
  have hX0 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by omega
  have hn : 0 < n := by omega
  have hX1 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1 := by omega
  have hb := rpow_third_bounds_q4z7m n ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) 6 2 0 (by omega) hX hXl hX0 (by norm_num)
  constructor
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hf := floor_scale_le_q4z7m 1 (n ^ 2) (by positivity)
    exact hf.trans (by simpa only [pow_zero, mul_one, one_mul, Nat.cast_one, one_div] using hb.1)
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hc := le_ceil_scale_q4z7m 1 (n ^ 2) (by positivity)
    refine le_trans ?_ hc
    simpa only [pow_zero, mul_one, one_mul, Nat.cast_one, one_div] using hb.2
/-- The Euler table at exponent `6 / 3`. -/
theorem euler_table_a6_q4z7m :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3)))) ≤ (@Rat.cast ℝ _ (((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 + (j + 1) ^ 2 - 1) / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 + (j + 1) ^ 2 - 1) / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25)))))))) := by
  apply eta_le_table_q4z7m ((((6 : ℕ) : ℝ)) / 3) (by norm_num) 30 (fun j => (@Nat.cast ℚ _ ((10 ^ 25 / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25))) (fun j => (@Nat.cast ℚ _ (((10 ^ 25 + (j + 1) ^ 2 - 1) / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25)))
  · intro j hj
    exact (enc_a6_q4z7m (j + 1) (by omega) (by omega)).1
  · intro j hj
    exact (enc_a6_q4z7m (j + 1) (by omega) (by omega)).2
/-- The Euler table equals a short rational. -/
theorem euler_table_value_a6_q4z7m : ((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 + (j + 1) ^ 2 - 1) / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 + (j + 1) ^ 2 - 1) / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 / (j + 1) ^ 2))) / (@Nat.cast ℚ _ (10 ^ 25)))))) = (17662345054331360908600629878161977 / 21474836480000000000000000000000000 : ℚ) := by
  decide +kernel
/-- The quotient bound: the full series at `6/3` is at most `Q`. -/
theorem zeta_le_a6_q4z7m : (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((6 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ))) := by
  have hd : (@Rat.cast ℝ _ ((31249999999740113249373259149005667364841805372167886847325969056411129 / 62499999999740113249373259149005667364841805372167886847325969056411129 : ℚ))) ≤ 1 - (2 : ℝ) ^ (1 - ((6 : ℕ) : ℝ) / 3) := by
    have h2 := two_pow_neg_le_q4z7m ((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1))) 6 (X_two_facts_q4z7m).1 (X_two_facts_q4z7m).2
    have e1 : (1 : ℝ) - (2 : ℝ) ^ (1 - ((6 : ℕ) : ℝ) / 3) = 1 - 2 * (2 : ℝ) ^ (-((((6 : ℕ) : ℝ)) / 3)) := by
      have hs : (1 : ℝ) - ((6 : ℕ) : ℝ) / 3 = 1 + (-((((6 : ℕ) : ℝ)) / 3)) := by ring
      rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hq : (31249999999740113249373259149005667364841805372167886847325969056411129 / 62499999999740113249373259149005667364841805372167886847325969056411129 : ℚ) = (1 - 2 * (((((10 ^ 12 : ℕ) : ℚ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℚ))) ^ (6 : ℕ)) : ℚ) := by decide +kernel
    have e2 : (@Rat.cast ℝ _ ((31249999999740113249373259149005667364841805372167886847325969056411129 / 62499999999740113249373259149005667364841805372167886847325969056411129 : ℚ))) = 1 - 2 * (((((10 ^ 12 : ℕ) : ℝ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℝ))) ^ (6 : ℕ)) := by
      rw [hq]
      push_cast
      ring
    rw [e1, e2]
    linarith
  have hQ : ((17662345054331360908600629878161977 / 21474836480000000000000000000000000 : ℚ) / (31249999999740113249373259149005667364841805372167886847325969056411129 / 62499999999740113249373259149005667364841805372167886847325969056411129 : ℚ) : ℚ) = (1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ) := by decide +kernel
  have heta := euler_table_value_a6_q4z7m ▸ euler_table_a6_q4z7m
  exact zeta_le_of_eta_q4z7m ((((6 : ℕ) : ℝ)) / 3) (by norm_num) (17662345054331360908600629878161977 / 21474836480000000000000000000000000 : ℚ) (31249999999740113249373259149005667364841805372167886847325969056411129 / 62499999999740113249373259149005667364841805372167886847325969056411129 : ℚ) (1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ) hd heta hQ (by decide +kernel)
/-- The atanh upper bound at `6/3` is at most the rational `Z`. -/
theorem atanh_bound_a6_q4z7m : (((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((((1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ)) - 1) / (((1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ (2 * k + 1)) + 2 * (((((1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ)) - 1) / (((1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 33 / (1 - (((((1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ)) - 1) / (((1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 2)) + (0 : ℚ)) ≤ (49770030255178092941 / 100000000000000000000 : ℚ) := by
  decide +kernel
/-- The logarithm of the full series at `6/3` is at most `Z`. -/
theorem zeta_log_le_a6_q4z7m : Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((6 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((49770030255178092941 / 100000000000000000000 : ℚ))) := by
  refine zeta_log_le_q4z7m ((((6 : ℕ) : ℝ)) / 3) (by norm_num) (1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ) (49770030255178092941 / 100000000000000000000 : ℚ) (zeta_le_a6_q4z7m) ?_
  have h1 := log_rat_le_q4z7m (1103896565891119847322920903405603118334551848385623443627812317636171265343613100155198442018962567442033 / 671088639994418974526972202709560661253250271435290913153467910743968890927185920000000000000000000000000 : ℚ) (49770030255178092941 / 100000000000000000000 : ℚ) (by decide +kernel) (by decide +kernel) (by linarith [atanh_bound_a6_q4z7m])
  exact h1

/-- The enclosure of `n ^ (-7/3)` for `1 ≤ n ≤ 31`. -/
private lemma enc_a7_q4z7m (n : ℕ) (h1 : 1 ≤ n) (h31 : n ≤ 31) :
    (@Rat.cast ℝ _ ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / (n ^ 2 * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))) ≤ ((n : ℝ)) ^ (-(((7 : ℕ) : ℝ) / 3)) ∧
      ((n : ℝ)) ^ (-(((7 : ℕ) : ℝ) / 3)) ≤ (@Rat.cast ℝ _ ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + n ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) - 1) - 1) / (n ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25)))) := by
  have hn0 : 0 < n := by omega
  have hX : n * (10 : ℕ) ^ 36 ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 :=
    newton_fold_cube_q4z7m (n * 10 ^ 36) (List.range 9) _ (newton_start_cube_q4z7m (n * 10 ^ 36) (by positivity))
  have hXl : (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1) ^ 3 ≤ n * 10 ^ 36 := X_lower_31_q4z7m n h1 h31
  have hX2 : 2 ≤ ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by
    by_contra h
    have hX1 : ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) ≤ 1 := by omega
    have hb : (10 : ℕ) ^ 36 ≤ (1 : ℕ) ^ (3 : ℕ) := by
      calc (10 : ℕ) ^ 36 = 1 * 10 ^ 36 := (one_mul _).symm
        _ ≤ n * 10 ^ 36 := Nat.mul_le_mul_right _ h1
        _ ≤ (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) ^ 3 := hX
        _ ≤ 1 ^ 3 := Nat.pow_le_pow_left hX1 3
    norm_num at hb
  have hX0 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) := by omega
  have hn : 0 < n := by omega
  have hX1 : 0 < ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1 := by omega
  have hb := rpow_third_bounds_q4z7m n ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) 7 2 1 (by omega) hX hXl hX0 (by norm_num)
  constructor
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hf := floor_scale_le_q4z7m (10 ^ 12) (n ^ 2 * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1)))) (by positivity)
    exact hf.trans (by simpa only [pow_one] using hb.1)
  · simp only [Rat.cast_div, Rat.cast_natCast]
    have hc := le_ceil_scale_q4z7m (10 ^ 12) (n ^ 2 * (((List.range 9).foldl (fun x _ => x - (x ^ 3 - n * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (n * 10 ^ 36) / 3 + 1))) - 1)) (by positivity)
    refine le_trans ?_ hc
    simpa only [pow_one] using hb.2
/-- The Euler table at exponent `7 / 3`. -/
theorem euler_table_a7_q4z7m :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3)))) ≤ (@Rat.cast ℝ _ (((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) ^ 2 * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) ^ 2 * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))))) := by
  apply eta_le_table_q4z7m ((((7 : ℕ) : ℝ)) / 3) (by norm_num) 30 (fun j => (@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) ^ 2 * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25))) (fun j => (@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25)))
  · intro j hj
    exact (enc_a7_q4z7m (j + 1) (by omega) (by omega)).1
  · intro j hj
    exact (enc_a7_q4z7m (j + 1) (by omega) (by omega)).2
/-- The Euler table equals a short rational. -/
theorem euler_table_value_a7_q4z7m : ((∑ k ∈ Finset.range 31, (1 / (2 : ℚ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (if Even j then ((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose k j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) ^ 2 * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))) + (1 / (2 : ℚ) ^ 30) * (∑ j ∈ Finset.range (30 + 1), (if Even j then ((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ (((10 ^ 25 * 10 ^ 12 + (j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1) - 1) / ((j + 1) ^ 2 * ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1)))) - 1))))) / (@Nat.cast ℚ _ (10 ^ 25))) else -((Nat.choose 30 j : ℕ) : ℚ) * ((@Nat.cast ℚ _ ((10 ^ 25 * 10 ^ 12 / ((j + 1) ^ 2 * ((List.range 9).foldl (fun x _ => x - (x ^ 3 - (j + 1) * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 ((j + 1) * 10 ^ 36) / 3 + 1))))))) / (@Nat.cast ℚ _ (10 ^ 25)))))) = (18329862434637111953201095335697713 / 21474836480000000000000000000000000 : ℚ) := by
  decide +kernel
/-- The quotient bound: the full series at `7/3` is at most `Q`. -/
theorem zeta_le_a7_q4z7m : (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((7 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ))) := by
  have hd : (@Rat.cast ℝ _ ((23747532809023781606148408252251880706233809883862086701757164310002233080692935163 / 39372532809023781606148408252251880706233809883862086701757164310002233080692935163 : ℚ))) ≤ 1 - (2 : ℝ) ^ (1 - ((7 : ℕ) : ℝ) / 3) := by
    have h2 := two_pow_neg_le_q4z7m ((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1))) 7 (X_two_facts_q4z7m).1 (X_two_facts_q4z7m).2
    have e1 : (1 : ℝ) - (2 : ℝ) ^ (1 - ((7 : ℕ) : ℝ) / 3) = 1 - 2 * (2 : ℝ) ^ (-((((7 : ℕ) : ℝ)) / 3)) := by
      have hs : (1 : ℝ) - ((7 : ℕ) : ℝ) / 3 = 1 + (-((((7 : ℕ) : ℝ)) / 3)) := by ring
      rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hq : (23747532809023781606148408252251880706233809883862086701757164310002233080692935163 / 39372532809023781606148408252251880706233809883862086701757164310002233080692935163 : ℚ) = (1 - 2 * (((((10 ^ 12 : ℕ) : ℚ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℚ))) ^ (7 : ℕ)) : ℚ) := by decide +kernel
    have e2 : (@Rat.cast ℝ _ ((23747532809023781606148408252251880706233809883862086701757164310002233080692935163 / 39372532809023781606148408252251880706233809883862086701757164310002233080692935163 : ℚ))) = 1 - 2 * (((((10 ^ 12 : ℕ) : ℝ)) / ((((List.range 9).foldl (fun x _ => x - (x ^ 3 - 2 * 10 ^ 36) / (3 * x ^ 2)) (2 ^ (Nat.log 2 (2 * 10 ^ 36) / 3 + 1)) - 1 : ℕ) : ℝ))) ^ (7 : ℕ)) := by
      rw [hq]
      push_cast
      ring
    rw [e1, e2]
    linarith
  have hQ : ((18329862434637111953201095335697713 / 21474836480000000000000000000000000 : ℚ) / (23747532809023781606148408252251880706233809883862086701757164310002233080692935163 / 39372532809023781606148408252251880706233809883862086701757164310002233080692935163 : ℚ) : ℚ) = (721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ) := by decide +kernel
  have heta := euler_table_value_a7_q4z7m ▸ euler_table_a7_q4z7m
  exact zeta_le_of_eta_q4z7m ((((7 : ℕ) : ℝ)) / 3) (by norm_num) (18329862434637111953201095335697713 / 21474836480000000000000000000000000 : ℚ) (23747532809023781606148408252251880706233809883862086701757164310002233080692935163 / 39372532809023781606148408252251880706233809883862086701757164310002233080692935163 : ℚ) (721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ) hd heta hQ (by decide +kernel)
/-- The atanh upper bound at `7/3` is at most the rational `Z`. -/
theorem atanh_bound_a7_q4z7m : (((2 : ℚ) * (∑ k ∈ Finset.range 16, (1 : ℚ) / (2 * k + 1) * (((((721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ)) - 1) / (((721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ (2 * k + 1)) + 2 * (((((721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ)) - 1) / (((721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 33 / (1 - (((((721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ)) - 1) / (((721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ)) + 1) : ℚ)) ^ 2)) + (0 : ℚ)) ≤ (17361974824634168589 / 50000000000000000000 : ℚ) := by
  decide +kernel
/-- The logarithm of the full series at `7/3` is at most `Z`. -/
theorem zeta_log_le_a7_q4z7m : Real.log (∑' n : ℕ, ((n : ℝ)⁻¹) ^ ((((7 : ℕ) : ℝ)) / 3)) ≤ (@Rat.cast ℝ _ ((17361974824634168589 / 50000000000000000000 : ℚ))) := by
  refine zeta_log_le_q4z7m ((((7 : ℕ) : ℝ)) / 3) (by norm_num) (721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ) (17361974824634168589 / 50000000000000000000 : ℚ) (zeta_le_a7_q4z7m) ?_
  have h1 := log_rat_le_q4z7m (721693110092642221955591242076885889621315675728547188583031226147597365701780913230385888551335919217166274476382219 / 509974383877220778423268829829391729938837983903346102791817632225789983842727427716667146240000000000000000000000000 : ℚ) (17361974824634168589 / 50000000000000000000 : ℚ) (by decide +kernel) (by decide +kernel) (by linarith [atanh_bound_a7_q4z7m])
  exact h1




/-! ### The tail beyond 65536, the product bound and the final comparison -/
/-- A real power divided by a natural power of the same base. -/
private lemma rpow_div_nat_pow_q4z7m (p : ℝ) (hp : 0 < p) (y : ℝ) (k : ℕ) :
    p ^ y / p ^ k = p ^ (y - (k : ℝ)) := by
  rw [← Real.rpow_natCast p k, ← Real.rpow_sub hp]

/-- The exponent identity behind the tail bounds: `p ^ z = p ^ y / p ^ k` when `z = y - k`. -/
private lemma rpow_div_nat_pow_eq_q4z7m (p : ℝ) (hp : 0 < p) {y z : ℝ} (k : ℕ) (h : z = y - (k : ℝ)) :
    p ^ z = p ^ y / p ^ k := by
  rw [h, rpow_div_nat_pow_q4z7m p hp]

/-- One odd prime beyond the cutoff: its local mass is at most a combination of pure powers. -/
private lemma localMass_tail_bound_q4z7m (p : ℕ) (hp : Nat.Prime p) (hp6 : 65536 ≤ p) :
    localMass p ≤ ((@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((p : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) + 2 * ((p : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3))) + 3 * ((p : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((p : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3))) := by
  have hx : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hx6 : (65536 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp6
  have hxA : (p : ℝ) / ((p : ℝ) - 2) ≤ (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) := by
    have h1 : (p : ℝ) / ((p : ℝ) - 2) = 1 + 2 / ((p : ℝ) - 2) := by field_simp <;> ring
    have h2 : (1 : ℝ) / ((p : ℝ) - 2) ≤ 1 / (65534 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (65534 : ℝ)) (by linarith)
    have h3 : (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) = 1 + 2 / (65534 : ℝ) := by norm_num
    have h4 : (2 : ℝ) / ((p : ℝ) - 2) = 2 * ((1 : ℝ) / ((p : ℝ) - 2)) := by field_simp <;> ring
    have h5 : (2 : ℝ) / (65534 : ℝ) = 2 * ((1 : ℝ) / (65534 : ℝ)) := by field_simp <;> ring
    rw [h1, h3, h4, h5]
    exact add_le_add (le_rfl) (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h8 : (8 : ℝ) / ((p : ℝ) - 2) ≤ (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) / (p : ℝ) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2) (by linarith : (0 : ℝ) < (p : ℝ))]
    have h17 : (1048576 : ℝ) ≤ (17 : ℝ) * ((p : ℝ) - 2) := by nlinarith
    have hcast : (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) = 8 + 17 / (65536 : ℝ) := by norm_num
    rw [hcast]
    nlinarith
  have e1 : 4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2)) =
      (4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) ^ 2)) * ((p : ℝ) / ((p : ℝ) - 2)) := by field_simp <;> ring
  have e3 : 2 / ((p : ℝ) * ((p : ℝ) - 2)) = (2 / ((p : ℝ) ^ 2)) * ((p : ℝ) / ((p : ℝ) - 2)) := by field_simp <;> ring
  have e2 : (((3 * (p : ℝ) + 2) * ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2))) =
      ((((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / ((p : ℝ) ^ 2)) * ((3 * (p : ℝ) + 2) / ((p : ℝ) - 2)) := by field_simp <;> ring
  have e4 : (3 * (p : ℝ) + 2) / ((p : ℝ) - 2) = 3 + 8 / ((p : ℝ) - 2) := by field_simp <;> ring
  have hp0 : (0 : ℝ) < p := by linarith
  have e5 : ((p : ℝ)) ^ (-(((5 : ℕ) : ℝ) / 3)) = ((p : ℝ)) ^ (1 / 3 : ℝ) / ((p : ℝ) ^ 2) :=
    rpow_div_nat_pow_eq_q4z7m (p : ℝ) hp0 2 (by push_cast; ring)
  have e6 : (((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) = ((p : ℝ)) ^ (((2 : ℕ) : ℝ) / 3) := by
    rw [show (((2 : ℕ) : ℝ) / 3 : ℝ) = (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) by ring,
      Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ (p : ℝ))]
  have e7 : ((p : ℝ)) ^ (-(((4 : ℕ) : ℝ) / 3)) = ((p : ℝ)) ^ (((2 : ℕ) : ℝ) / 3) / ((p : ℝ) ^ 2) :=
    rpow_div_nat_pow_eq_q4z7m (p : ℝ) hp0 2 (by push_cast; ring)
  have e8 : ((p : ℝ)) ^ (-(((7 : ℕ) : ℝ) / 3)) = ((p : ℝ)) ^ (((2 : ℕ) : ℝ) / 3) / ((p : ℝ) ^ 3) :=
    rpow_div_nat_pow_eq_q4z7m (p : ℝ) hp0 3 (by push_cast; ring)
  have e6' : ((p : ℝ)) ^ (-(((6 : ℕ) : ℝ) / 3)) = 1 / ((p : ℝ) ^ 2) := by
    have h6 : (((6 : ℕ) : ℝ)) / 3 = (2 : ℝ) := by norm_num
    have e2 : (((2 : ℕ) : ℝ)) = (2 : ℝ) := by norm_num
    rw [h6, Real.rpow_neg hp0.le, ← e2, Real.rpow_natCast]
    exact (one_div _).symm
  have t1 : 4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2)) ≤ (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((p : ℝ)) ^ (-(((5 : ℕ) : ℝ) / 3))) := by
    calc 4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2)) = (4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) ^ 2)) * ((p : ℝ) / ((p : ℝ) - 2)) := e1
      _ ≤ (4 * ((p : ℝ) ^ (1 / 3 : ℝ)) / ((p : ℝ) ^ 2)) * (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) := mul_le_mul_of_nonneg_left hxA (by positivity)
      _ = (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((p : ℝ)) ^ (-(((5 : ℕ) : ℝ) / 3))) := by rw [mul_div_assoc, e5]; ring
  have t3 : 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (2 * ((p : ℝ)) ^ (-(((6 : ℕ) : ℝ) / 3))) := by
    calc 2 / ((p : ℝ) * ((p : ℝ) - 2)) = (2 / ((p : ℝ) ^ 2)) * ((p : ℝ) / ((p : ℝ) - 2)) := e3
      _ ≤ (2 / ((p : ℝ) ^ 2)) * (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) := mul_le_mul_of_nonneg_left hxA (by positivity)
      _ = (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (2 * ((p : ℝ)) ^ (-(((6 : ℕ) : ℝ) / 3))) := by rw [e6']; ring
  have t2 : (((3 * (p : ℝ) + 2) * ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2))) ≤
      3 * ((p : ℝ)) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((p : ℝ)) ^ (-(((7 : ℕ) : ℝ) / 3)) := by
    have hB : ((3 * (p : ℝ) + 2) / ((p : ℝ) - 2)) ≤ 3 + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) / (p : ℝ) := by
      rw [e4]
      linarith
    calc (((3 * (p : ℝ) + 2) * ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / (((p : ℝ) ^ 2) * ((p : ℝ) - 2))) =
        ((((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / ((p : ℝ) ^ 2)) * ((3 * (p : ℝ) + 2) / ((p : ℝ) - 2)) := e2
      _ ≤ ((((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / ((p : ℝ) ^ 2)) * (3 + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 3 * ((p : ℝ)) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((p : ℝ)) ^ (-(((7 : ℕ) : ℝ) / 3)) := by
        rw [e6, e7, e8]
        have hkk : (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) = (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) := by norm_num
        rw [hkk]
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp <;> ring
  rw [localMass_odd_q4z7m p hp (by omega)]
  linarith
/-- The prime powers beyond 65536 at exponent `4/3`. -/
theorem tail_sum_le_a4_q4z7m : (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) else 0)) ≤ (@Rat.cast ℝ _ ((54660719171769789350511 / 10000000000000000000000000 : ℚ))) := by
  have h1 := tail_le_q4z7m ((((4 : ℕ) : ℝ)) / 3) (by norm_num) 65536
  have h2 := zeta_log_le_a4_q4z7m
  have h3 := H_head_lower_a4_q4z7m
  have hH : (@Rat.cast ℝ _ ((12757282259115864331049489 / 10000000000000000000000000 : ℚ))) = ((((12757282259115864331049489 : ℕ) : ℝ)) / ((10 ^ 25 : ℕ) : ℝ)) := by norm_num
  have hsub : (@Rat.cast ℝ _ ((54660719171769789350511 / 10000000000000000000000000 : ℚ))) = (@Rat.cast ℝ _ ((32029857445719085301 / 25000000000000000000 : ℚ))) - (@Rat.cast ℝ _ ((12757282259115864331049489 / 10000000000000000000000000 : ℚ))) := by
    rw [← Rat.cast_sub]
    congr 1
    ring
  rw [hsub, hH]
  linarith
/-- The prime powers beyond 65536 at exponent `5/3`. -/
theorem tail_sum_le_a5_q4z7m : (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) else 0)) ≤ (@Rat.cast ℝ _ ((741250100082841749601 / 10000000000000000000000000 : ℚ))) := by
  have h1 := tail_le_q4z7m ((((5 : ℕ) : ℝ)) / 3) (by norm_num) 65536
  have h2 := zeta_log_le_a5_q4z7m
  have h3 := H_head_lower_a5_q4z7m
  have hH : (@Rat.cast ℝ _ ((7530023622741908159450399 / 10000000000000000000000000 : ℚ))) = ((((7530023622741908159450399 : ℕ) : ℝ)) / ((10 ^ 25 : ℕ) : ℝ)) := by norm_num
  have hsub : (@Rat.cast ℝ _ ((741250100082841749601 / 10000000000000000000000000 : ℚ))) = (@Rat.cast ℝ _ ((18826912182104977503 / 25000000000000000000 : ℚ))) - (@Rat.cast ℝ _ ((7530023622741908159450399 / 10000000000000000000000000 : ℚ))) := by
    rw [← Rat.cast_sub]
    congr 1
    ring
  rw [hsub, hH]
  linarith
/-- The prime powers beyond 65536 at exponent `6/3`. -/
theorem tail_sum_le_a6_q4z7m : (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3)) else 0)) ≤ (@Rat.cast ℝ _ ((6345105488118219511 / 5000000000000000000000000 : ℚ))) := by
  have h1 := tail_le_q4z7m ((((6 : ℕ) : ℝ)) / 3) (by norm_num) 65536
  have h2 := zeta_log_le_a6_q4z7m
  have h3 := H_head_lower_a6_q4z7m
  have hH : (@Rat.cast ℝ _ ((2488495167653416528830489 / 5000000000000000000000000 : ℚ))) = ((((4976990335306833057660978 : ℕ) : ℝ)) / ((10 ^ 25 : ℕ) : ℝ)) := by norm_num
  have hsub : (@Rat.cast ℝ _ ((6345105488118219511 / 5000000000000000000000000 : ℚ))) = (@Rat.cast ℝ _ ((49770030255178092941 / 100000000000000000000 : ℚ))) - (@Rat.cast ℝ _ ((2488495167653416528830489 / 5000000000000000000000000 : ℚ))) := by
    rw [← Rat.cast_sub]
    congr 1
    ring
  rw [hsub, hH]
  linarith
/-- The prime powers beyond 65536 at exponent `7/3`. -/
theorem tail_sum_le_a7_q4z7m : (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3)) else 0)) ≤ (@Rat.cast ℝ _ ((9661417418018717 / 400000000000000000000000 : ℚ))) := by
  have h1 := tail_le_q4z7m ((((7 : ℕ) : ℝ)) / 3) (by norm_num) 65536
  have h2 := zeta_log_le_a7_q4z7m
  have h3 := H_head_lower_a7_q4z7m
  have hH : (@Rat.cast ℝ _ ((138895788935655930693283 / 400000000000000000000000 : ℚ))) = ((((3472394723391398267332075 : ℕ) : ℝ)) / ((10 ^ 25 : ℕ) : ℝ)) := by norm_num
  have hsub : (@Rat.cast ℝ _ ((9661417418018717 / 400000000000000000000000 : ℚ))) = (@Rat.cast ℝ _ ((17361974824634168589 / 50000000000000000000 : ℚ))) - (@Rat.cast ℝ _ ((138895788935655930693283 / 400000000000000000000000 : ℚ))) := by
    rw [← Rat.cast_sub]
    congr 1
    ring
  rw [hsub, hH]
  linarith
/-- The shifted power sums are summable. -/
private lemma summable_shift_pow_q4z7m (a : ℕ) (ha : 4 ≤ a) (M : ℕ) :
    Summable (fun k : ℕ => ((k + M : ℕ) : ℝ) ^ (-((((a : ℕ) : ℝ)) / 3))) := by
  have ha' : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-((((a : ℕ) : ℝ)) / 3))) := by
    rw [Real.summable_nat_rpow]
    linarith
  exact (summable_nat_add_iff M).mpr h

/-- The indicator power sums are summable. -/
private lemma summable_ind_pow_q4z7m (a : ℕ) (ha : 4 ≤ a) (M : ℕ) :
    Summable (fun k : ℕ => (if (k + M).Prime then ((k + M : ℕ) : ℝ) ^ (-((((a : ℕ) : ℝ)) / 3)) else 0)) :=
  Summable.of_nonneg_of_le (fun k => by split_ifs <;> [positivity; exact le_rfl]) (fun k => by
    split_ifs <;> [exact le_rfl; positivity]) (summable_shift_pow_q4z7m a ha M)

/-- The tail combination is summable. -/
private lemma summable_tail_bound_q4z7m : Summable (fun k : ℕ => (if (k + 65536).Prime then ((@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) + 2 * ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3))) + 3 * ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3))) else 0)) := by
  have h4 := summable_ind_pow_q4z7m 4 (by norm_num) 65536
  have h5 := summable_ind_pow_q4z7m 5 (by norm_num) 65536
  have h6 := summable_ind_pow_q4z7m 6 (by norm_num) 65536
  have h7 := summable_ind_pow_q4z7m 7 (by norm_num) 65536
  have h1 : Summable (fun k : ℕ => (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) else 0) + 2 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3)) else 0))) :=
    Summable.mul_left _ (Summable.add (Summable.mul_left (4 : ℝ) h5) (Summable.mul_left (2 : ℝ) h6))
  have h2 : Summable (fun k : ℕ => 3 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) else 0)) := Summable.mul_left (3 : ℝ) h4
  have h3 : Summable (fun k : ℕ => (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3)) else 0)) := Summable.mul_left _ h7
  have e : (fun k : ℕ => (if (k + 65536).Prime then ((@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) + 2 * ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3))) + 3 * ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3))) else 0)) = fun k : ℕ =>
      (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * ((4 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) else 0)) + (2 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3)) else 0))) + ((3 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) else 0)) + ((@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3)) else 0))) := by
    funext k
    by_cases hp : (k + 65536).Prime
    · simp only [if_pos hp]
      ring
    · simp only [if_neg hp, mul_zero, add_zero]
  rw [e]
  exact Summable.add h1 (Summable.add h2 h3)

/-- The logarithmic tail beyond 65536 is summable: it is nonnegative and bounded by the tail bound. -/
private lemma summable_log_mass_q4z7m :
    Summable (fun k : ℕ => (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0)) := by
  have hn : ∀ k : ℕ, 0 ≤ (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0) := by
    intro k
    by_cases hp : (k + 65536).Prime
    · rw [if_pos hp]
      exact Real.log_nonneg (x := 1 + localMass (k + 65536)) (by linarith [localMass_nonneg (k + 65536)])
    · rw [if_neg hp]
  have hle : ∀ k : ℕ, (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0) ≤ (if (k + 65536).Prime then ((@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) + 2 * ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3))) + 3 * ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3))) else 0) := by
    intro k
    by_cases hp : (k + 65536).Prime
    · rw [if_pos hp, if_pos hp]
      have hlog : Real.log (1 + localMass (k + 65536)) ≤ localMass (k + 65536) := by
        refine le_trans (Real.log_le_sub_one_of_pos (x := 1 + localMass (k + 65536))
          (by linarith [localMass_nonneg (k + 65536)])) ?_
        simp
      exact hlog.trans (localMass_tail_bound_q4z7m (k + 65536) hp (by omega))
    · rw [if_neg hp, if_neg hp]
  exact Summable.of_nonneg_of_le hn hle summable_tail_bound_q4z7m

/-- The logarithmic tail beyond 65536 is at most the rational `T`. -/
theorem H_tail_le_q4z7m : (∑' k : ℕ, (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0)) ≤ (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) := by
  have hterm : ∀ k : ℕ, (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0) ≤ (if (k + 65536).Prime then ((@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) + 2 * ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3))) + 3 * ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3))) else 0) := by
    intro k
    by_cases hp : (k + 65536).Prime
    · rw [if_pos hp, if_pos hp]
      have hlog : Real.log (1 + localMass (k + 65536)) ≤ localMass (k + 65536) := by
        refine le_trans (Real.log_le_sub_one_of_pos (by linarith [localMass_nonneg (k + 65536)])) ?_
        simp
      exact hlog.trans (localMass_tail_bound_q4z7m (k + 65536) hp (by omega))
    · simp only [if_neg hp, le_refl]
  have hsumB := summable_tail_bound_q4z7m
  have hsumA := summable_log_mass_q4z7m
  have hle := Summable.tsum_le_tsum hterm hsumA hsumB
  have h4 := summable_ind_pow_q4z7m 4 (by norm_num) 65536
  have h5 := summable_ind_pow_q4z7m 5 (by norm_num) 65536
  have h6 := summable_ind_pow_q4z7m 6 (by norm_num) 65536
  have h7 := summable_ind_pow_q4z7m 7 (by norm_num) 65536
  have hsplit : (∑' k : ℕ, (if (k + 65536).Prime then ((@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) + 2 * ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3))) + 3 * ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3))) else 0)) = (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) else 0)) + 2 * (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3)) else 0))) + 3 * (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) else 0)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3)) else 0)) := by
    have hcongr : (fun k : ℕ => (if (k + 65536).Prime then ((@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) + 2 * ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3))) + 3 * ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3))) else 0)) = fun k : ℕ =>
        (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * ((4 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) else 0)) + (2 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3)) else 0))) + ((3 * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((4 : ℕ) : ℝ) / 3)) else 0)) + ((@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3)) else 0))) := by
      funext k
      by_cases hp : (k + 65536).Prime
      · simp only [if_pos hp]
        ring
      · simp only [if_neg hp, mul_zero, add_zero]
    rw [hcongr]
    rw [Summable.tsum_add (Summable.mul_left _ (Summable.add (Summable.mul_left (4 : ℝ) h5) (Summable.mul_left (2 : ℝ) h6)))
      (Summable.add (Summable.mul_left (3 : ℝ) h4) (Summable.mul_left _ h7))]
    rw [Summable.tsum_add (Summable.mul_left (3 : ℝ) h4) (Summable.mul_left _ h7)]
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rw [Summable.tsum_add (Summable.mul_left (4 : ℝ) h5) (Summable.mul_left (2 : ℝ) h6)]
    rw [tsum_mul_left, tsum_mul_left]
    ring
  have hT : ((32768 / 32767 : ℚ) * (4 * ((18826912182104977503 / 25000000000000000000 : ℚ) - (7530023622741908159450399 / 10000000000000000000000000 : ℚ)) + 2 * ((49770030255178092941 / 100000000000000000000 : ℚ) - (2488495167653416528830489 / 5000000000000000000000000 : ℚ))) + 3 * ((32029857445719085301 / 25000000000000000000 : ℚ) - (12757282259115864331049489 / 10000000000000000000000000 : ℚ)) + ((524305 / 65536 : ℚ)) * ((17361974824634168589 / 50000000000000000000 : ℚ) - (138895788935655930693283 / 400000000000000000000000 : ℚ)) : ℚ) = (2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ) := by decide +kernel
  have u4 := tail_sum_le_a4_q4z7m
  have u5 := tail_sum_le_a5_q4z7m
  have u6 := tail_sum_le_a6_q4z7m
  have u7 := tail_sum_le_a7_q4z7m
  have hc0 : (0 : ℝ) ≤ (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) := by norm_num
  have hk0 : (0 : ℝ) ≤ (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) := by norm_num
  have stepA : (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((5 : ℕ) : ℝ) / 3)) else 0)) + 2 * (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((6 : ℕ) : ℝ) / 3)) else 0))) ≤ (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * (@Rat.cast ℝ _ ((741250100082841749601 / 10000000000000000000000000 : ℚ))) + 2 * (@Rat.cast ℝ _ ((6345105488118219511 / 5000000000000000000000000 : ℚ)))) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    linarith
  have stepB : (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * (∑' k : ℕ, (if (k + 65536).Prime then ((k + 65536 : ℕ) : ℝ) ^ (-(((7 : ℕ) : ℝ) / 3)) else 0)) ≤ (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * (@Rat.cast ℝ _ ((9661417418018717 / 400000000000000000000000 : ℚ))) := mul_le_mul_of_nonneg_left u7 hk0
  have hval : (@Rat.cast ℝ _ ((32768 / 32767 : ℚ))) * (4 * (@Rat.cast ℝ _ ((741250100082841749601 / 10000000000000000000000000 : ℚ))) + 2 * (@Rat.cast ℝ _ ((6345105488118219511 / 5000000000000000000000000 : ℚ)))) + 3 * (@Rat.cast ℝ _ ((54660719171769789350511 / 10000000000000000000000000 : ℚ))) + (@Rat.cast ℝ _ ((524305 / 65536 : ℚ))) * (@Rat.cast ℝ _ ((9661417418018717 / 400000000000000000000000 : ℚ))) = (@Rat.cast ℝ _ (((32768 / 32767 : ℚ) * (4 * ((18826912182104977503 / 25000000000000000000 : ℚ) - (7530023622741908159450399 / 10000000000000000000000000 : ℚ)) + 2 * ((49770030255178092941 / 100000000000000000000 : ℚ) - (2488495167653416528830489 / 5000000000000000000000000 : ℚ))) + 3 * ((32029857445719085301 / 25000000000000000000 : ℚ) - (12757282259115864331049489 / 10000000000000000000000000 : ℚ)) + ((524305 / 65536 : ℚ)) * ((17361974824634168589 / 50000000000000000000 : ℚ) - (138895788935655930693283 / 400000000000000000000000 : ℚ)) : ℚ))) := by
    push_cast
    ring
  rw [hT] at hval
  linarith

/-- The partial sum of masses is at most the Euler product below `M`. -/
theorem sum_mass_le_prod_q4z7m (M : ℕ) : ∑ n ∈ Finset.range M, mass n ≤ ∏ p ∈ M.primesBelow, (1 + localMass p) := by
  have H := (hasSum_subtype_iff_indicator (f := mass) (s := (M.smoothNumbers : Set ℕ))).mp
    (LeanLab.RieselVaughan1983.Lemma2.smooth_mass_hasSum M)
  have hi : ∑ n ∈ Finset.range M, mass n = ∑ n ∈ Finset.range M, (M.smoothNumbers : Set ℕ).indicator mass n := by
    apply Finset.sum_congr rfl
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Set.indicator_apply]; split_ifs <;> simp [mass_zero]
    · rw [Set.indicator_of_mem]
      exact Nat.mem_smoothNumbers_of_lt hn0 (Finset.mem_range.mp hn)
  rw [hi]
  exact sum_le_hasSum _ (fun n _ => by
    by_cases hn : n ∈ (M.smoothNumbers : Set ℕ)
    · rw [Set.indicator_of_mem hn]; exact mass_nonneg n
    · rw [Set.indicator_of_notMem hn]) H

/-- The product below `M` is at most the head value times the exponential tail. -/
theorem H_prod_le_q4z7m (M : ℕ) (hM : 65536 ≤ M) :
    ∏ p ∈ M.primesBelow, (1 + localMass p) ≤ ((((246856252154497982 : ℕ) : ℝ)) / ((10 ^ 15 : ℕ) : ℝ)) * Real.exp (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (p := fun p => p < 65536)]
  have hlow : M.primesBelow.filter (fun p => p < 65536) = Nat.primesBelow 65536 := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, h2⟩, h1⟩
  have hlog : (∑ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), Real.log (1 + localMass p)) ≤ (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) := by
    have hsub : M.primesBelow.filter (fun p => ¬ p < 65536) ⊆ (Finset.Ico 65536 M).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hp.1.1⟩, hp.1.2⟩
    have hle1 : (∑ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), Real.log (1 + localMass p)) ≤
        ∑ p ∈ (Finset.Ico 65536 M).filter Nat.Prime, Real.log (1 + localMass p) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
        exact Real.log_nonneg (x := 1 + localMass p) (by linarith [localMass_nonneg p]))
    have hle2 : (∑ p ∈ (Finset.Ico 65536 M).filter Nat.Prime, Real.log (1 + localMass p)) =
        ∑ k ∈ Finset.range (M - 65536), (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0) := by
      rw [Finset.sum_filter Nat.Prime (fun p => Real.log (1 + localMass p)),
        Finset.sum_Ico_eq_sum_range (fun p => if Nat.Prime p then Real.log (1 + localMass p) else 0) 65536 M]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.add_comm 65536 k]
    have hsum := summable_log_mass_q4z7m
    calc (∑ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), Real.log (1 + localMass p)) ≤
        ∑ p ∈ (Finset.Ico 65536 M).filter Nat.Prime, Real.log (1 + localMass p) := hle1
      _ = ∑ k ∈ Finset.range (M - 65536), (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0) := hle2
      _ ≤ ∑' k : ℕ, (if (k + 65536).Prime then Real.log (1 + localMass (k + 65536)) else 0) :=
        sum_le_hasSum _ (fun k _ => by
          by_cases hp : (k + 65536).Prime
          · rw [if_pos hp]
            exact Real.log_nonneg (x := 1 + localMass (k + 65536)) (by linarith [localMass_nonneg (k + 65536)])
          · rw [if_neg hp]) hsum.hasSum
      _ ≤ _ := H_tail_le_q4z7m
  have h2 : ∏ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), (1 + localMass p) ≤ Real.exp (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) := by
    calc ∏ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), (1 + localMass p) =
        ∏ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), Real.exp (Real.log (1 + localMass p)) :=
      Finset.prod_congr rfl (fun p _ =>
        (Real.exp_log (x := 1 + localMass p) (by linarith [localMass_nonneg p])).symm)
      _ = Real.exp (∑ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), Real.log (1 + localMass p)) :=
        (Real.exp_sum _ (fun p => Real.log (1 + localMass p))).symm
      _ ≤ Real.exp (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) := Real.exp_le_exp.mpr hlog
  have hprod0 : (0 : ℝ) ≤ ∏ p ∈ Nat.primesBelow 65536, (1 + localMass p) :=
    Finset.prod_nonneg (fun p _ => by linarith [localMass_nonneg p])
  calc (∏ p ∈ M.primesBelow.filter (fun p => p < 65536), (1 + localMass p)) *
        (∏ p ∈ M.primesBelow.filter (fun p => ¬ p < 65536), (1 + localMass p)) ≤
      (∏ p ∈ M.primesBelow.filter (fun p => p < 65536), (1 + localMass p)) * Real.exp (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) :=
        mul_le_mul_of_nonneg_left h2 (by rw [hlow]; exact hprod0)
    _ = (∏ p ∈ Nat.primesBelow 65536, (1 + localMass p)) * Real.exp (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) := by rw [hlow]
    _ ≤ ((((246856252154497982 : ℕ) : ℝ)) / ((10 ^ 15 : ℕ) : ℝ)) * Real.exp (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) :=
        mul_le_mul_of_nonneg_right H_head_prod_le_q4z7m (by positivity)

/-- The exponential of the tail constant is at most the rational `E`. -/
theorem H_exp_le_q4z7m : Real.exp (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) ≤ (@Rat.cast ℝ _ ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ))) := by
  have hE : (0 : ℝ) < (@Rat.cast ℝ _ ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ))) := by norm_num
  apply (Real.le_log_iff_exp_le hE).mp
  have hz0 : (0 : ℝ) ≤ (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ))) := by norm_num
  have hz1 : (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ))) ≤ 1 / 3 := by norm_num
  have hlo := (atanh_bounds_f7q4z7m (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ))) hz0 hz1 10).1
  have hratio : (1 + (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)))) / (1 - (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)))) = (@Rat.cast ℝ _ ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ))) := by
    push_cast
    field_simp [(by linarith : (0 : ℝ) < (@Rat.cast ℝ _ ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ))) + 1).ne']
    ring
  have hlog : Real.log (1 + (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)))) - Real.log (1 - (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)))) = Real.log (@Rat.cast ℝ _ ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ))) := by
    rw [← Real.log_div (x := 1 + (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)))) (y := 1 - (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ))))
      (by linarith [hz0] : (1 : ℝ) + (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ))) ≠ 0) (by linarith [hz1] : (1 : ℝ) - (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ))) ≠ 0)]
    exact congrArg Real.log hratio
  have hcast : (∑ k ∈ Finset.range 10, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (@Rat.cast ℝ _ ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ))) ^ (2 * k + 1)) = (@Rat.cast ℝ _ ((∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * k + 1) * ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)) ^ (2 * k + 1))))) := by
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  rw [hcast] at hlo
  have hlow : ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ) : ℚ) ≤ (∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * k + 1) * ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)) ^ (2 * k + 1))) := by decide +kernel
  have hlow' : (@Rat.cast ℝ _ ((∑ k ∈ Finset.range 10, (2 : ℚ) * (1 / (2 * k + 1) * ((((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) - 1) / ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) + 1) : ℚ)) ^ (2 * k + 1))))) ≥ (@Rat.cast ℝ _ ((2868513588523635687583679174583 / 171793448960000000000000000000000 : ℚ))) := by exact_mod_cast hlow
  linarith

/-- The final comparison. -/
theorem H_final_q4z7m : ((((246856252154497982 : ℕ) : ℝ)) / ((10 ^ 15 : ℕ) : ℝ)) * (@Rat.cast ℝ _ ((2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ))) ≤ ((25101274 / 10 ^ 5 : ℚ) : ℝ) := by
  have h : ((246856252154497982 : ℕ) : ℚ) / 10 ^ 15 * (2091130770553833852004380451737756289913666478761754367560366722079000471110666647355599156808211039857657939399573870263094494001669898009597311445809389821696550382745716384007878596708708544996149058816041 / 2056504099280506568534000271541778146094659785835598917067079680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ (25101274 / 10 ^ 5 : ℚ) := by decide +kernel
  have hA : ((((246856252154497982 : ℕ) : ℝ)) / ((10 ^ 15 : ℕ) : ℝ)) = ((@Rat.cast ℝ _ ((((246856252154497982 : ℕ) : ℚ)) / 10 ^ 15))) := by
    simp only [Rat.cast_div, Rat.cast_natCast] <;> rfl
  rw [hA, ← Rat.cast_mul]
  exact_mod_cast h


end
end LeanLab.RieselVaughan1983.S106SplitDecomp93.HSharp
