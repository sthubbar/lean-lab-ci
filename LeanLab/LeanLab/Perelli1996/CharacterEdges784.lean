import LeanLab.PNTPort.Gallagher.Basic
import LeanLab.PNTPort.LargeSieve.Multiplicative
import LeanLab.Perelli1996.TotientRatio320

/-!
Perelli 1996, page 485, equation 25.
The clipped ends of the discrete Gallagher variance.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.CharacterEdges784

open Finset LeanLab.PNTPort LeanLab.PNTPort.LargeSieve
open scoped ArithmeticFunction.vonMangoldt

/-- Perelli and Pintz 1993 page 47 equation 21, used at Perelli page 485.
In a finite integer window of length L, each residue occurs at most
one plus the integer quotient of L by q times. -/
theorem card_residue_window_le (M L m q : ℕ) (b : ZMod q) :
    ((range M).filter (fun n : ℕ => n ≤ m ∧ m < n + L ∧ (n : ZMod q) = b)).card ≤
      L / q + 1 := by
  let c := m + 1 - L
  let S := (range M).filter (fun n : ℕ => n ≤ m ∧ m < n + L ∧ (n : ZMod q) = b)
  have hh (n : ℕ) (hn : n ∈ S) : c ≤ n ∧ n - c ≤ L ∧ (n : ZMod q) = b := by
    obtain ⟨_, hnm, hml, hnq⟩ := Finset.mem_filter.mp hn
    refine ⟨?_, ?_, hnq⟩ <;> simp only [c] <;> omega
  refine (Finset.card_le_card_of_injOn (fun n => (n - c) / q)
    (s := S) (t := range (L / q + 1)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro n hn
    change (n - c) / q ∈ range (L / q + 1)
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (hh n hn).2.1
  · intro n hn p hp hdiv
    obtain ⟨hnc, _, hnq⟩ := hh n hn
    obtain ⟨hpc, _, hpq⟩ := hh p hp
    have hmod : (n - c) % q = (p - c) % q := by
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_sub hnc, Nat.cast_sub hpc, hnq, hpq]
    change (n - c) / q = (p - c) / q at hdiv
    have hnp : n - c = p - c := by
      calc n - c = (n - c) % q + q * ((n - c) / q) := (Nat.mod_add_div _ _).symm
        _ = (p - c) % q + q * ((p - c) / q) := by rw [hmod, hdiv]
        _ = p - c := Nat.mod_add_div _ _
    omega

example : ((range 6).filter (fun n : ℕ => n ≤ 5 ∧ 5 < n + 4 ∧ (n : ZMod 2) = 0)).card ≤ 3 := by
  exact card_residue_window_le 6 4 5 2 0


/-- Perelli and Pintz 1993 page 47 equation 21, used at Perelli page 485.
Orthogonality in the character variable bounds a window energy by
its coefficient squares times the maximum size of a residue fiber. -/
theorem character_window_energy_le (a : ℕ → ℂ) (M L m q : ℕ) [NeZero q] :
    (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
      ‖Gallagher.win (fun n => a n * χ (n : ZMod q)) M L m‖ ^ 2 ≤
      ((q : ℝ) + L) * ∑ n ∈ (range M).filter (fun n => n ≤ m ∧ m < n + L), ‖a n‖ ^ 2 := by
  classical
  let S := (range M).filter (fun n => n ≤ m ∧ m < n + L)
  let T (b : ZMod q) := S.filter (fun n : ℕ => (n : ZMod q) = b)
  let A (b : ZMod q) := ∑ n ∈ T b, a n
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hχ (χ : DirichletCharacter ℂ q) : Gallagher.win (fun n => a n * χ (n : ZMod q)) M L m =
      ∑ b : ZMod q, χ b * A b := by
    calc Gallagher.win (fun n => a n * χ (n : ZMod q)) M L m =
        ∑ n ∈ S, χ (n : ZMod q) * a n := by
          exact Finset.sum_congr rfl (fun n _ => mul_comm (a n) (χ (n : ZMod q)))
      _ = ∑ b : ZMod q, χ b * A b := by
        calc (∑ n ∈ S, χ (n : ZMod q) * a n) =
            ∑ b : ZMod q, ∑ n ∈ T b, χ (n : ZMod q) * a n := by
              symm
              exact Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod q)))
                (g := fun n : ℕ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _) _
          _ = _ := by
            simp only [A, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n hn => ?_
            rw [(Finset.mem_filter.mp hn).2]
  simp_rw [hχ]
  rw [sum_chars_normSq, ← mul_assoc, div_mul_cancel₀ _ hφ.ne']
  have hcount (b : ZMod q) : (T b).card ≤ L / q + 1 := by
    simpa only [T, S, Finset.filter_filter, and_assoc] using card_residue_window_le M L m q b
  have hAB (b : ZMod q) :
      ‖A b‖ ^ 2 ≤ ((L / q + 1 : ℕ) : ℝ) * ∑ n ∈ T b, ‖a n‖ ^ 2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg (A b)) (norm_sum_le (T b) a) 2
    have h₂ := sq_sum_le_card_mul_sum_sq (s := T b) (f := fun n => ‖a n‖)
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount b)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hqL : (q : ℝ) * ((L / q + 1 : ℕ) : ℝ) ≤ (q : ℝ) + L := by
    have hh : (q : ℝ) * ((L / q : ℕ) : ℝ) ≤ L := by
      exact_mod_cast Nat.mul_div_le L q
    push_cast
    nlinarith
  calc (q : ℝ) * ∑ b : ZMod q, (if IsUnit b then ‖A b‖ ^ 2 else 0)
      ≤ (q : ℝ) * ∑ b : ZMod q, ((L / q + 1 : ℕ) : ℝ) * ∑ n ∈ T b, ‖a n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hq.le
        split_ifs
        · exact hAB b
        · positivity
    _ = ((q : ℝ) * ((L / q + 1 : ℕ) : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
      rw [← Finset.mul_sum, ← mul_assoc]
      congr 1
      exact Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod q)))
        (g := fun n : ℕ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _) _
    _ ≤ _ := mul_le_mul_of_nonneg_right hqL (Finset.sum_nonneg fun _ _ => sq_nonneg _)

example := character_window_energy_le (fun n => (n : ℂ)) 6 4 5 2


/-- Perelli and Pintz 1993 pages 47 and 48 equations 21 to 23.
Character orthogonality gives a uniform squared centered window bound
with one factor of the window length saved at small moduli. -/
theorem centered_character_window_energy_le (M L m q : ℕ) [NeZero q] (hqM : q ≤ M)
    (good : DirichletCharacter ℂ q → Prop) [DecidablePred good] :
    (q : ℝ) / q.totient * (∑ χ : DirichletCharacter ℂ q, if good χ then
      ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0)) M L m‖ ^ 2
      else 0) ≤ 6 * ((q : ℝ) + L) * L * (1 + Real.log M) ^ 2 := by
  classical
  let E := 1 + Real.log M
  let P := (q : ℝ) / q.totient
  have hq : 0 < q := NeZero.pos q
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hq.trans_le hqM
  have hE : 1 ≤ E := by dsimp [E]; linarith [Real.log_nonneg hM]
  have hlogq : Real.log (q : ℝ) ≤ Real.log M :=
    Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqM)
  have hPE : P ≤ 2 * E ^ 2 := by
    calc P ≤ 2 * (1 + Real.log q) := TotientRatio320.ratio_le_log q hq
      _ ≤ 2 * E := by dsimp [E]; linarith
      _ ≤ 2 * E ^ 2 := by nlinarith
  have hΛ (n : ℕ) (hn : n < M) : ‖(Λ n : ℂ)‖ ≤ E := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    by_cases hn0 : n = 0
    · simp [hn0]
      linarith
    · have hnm : (n : ℝ) ≤ M := by exact_mod_cast hn.le
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hnm).trans
          (by dsimp [E]; linarith))
  let S := (range M).filter (fun n => n ≤ m ∧ m < n + L)
  let W (χ : DirichletCharacter ℂ q) := Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q)) M L m
  have hS : S.card ≤ L := by
    have hsub : S ⊆ Ico (m + 1 - L) (m + 1) := by
      intro n hn
      simp only [S, mem_filter, mem_range, mem_Ico] at hn ⊢
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega
  have hS' : (S.card : ℝ) ≤ L := by exact_mod_cast hS
  have henergy : P * ∑ χ, ‖W χ‖ ^ 2 ≤ ((q : ℝ) + L) * L * E ^ 2 := by
    refine (character_window_energy_le (fun n => (Λ n : ℂ)) M L m q).trans ?_
    have hterm : (∑ n ∈ S, ‖(Λ n : ℂ)‖ ^ 2) ≤ (L : ℝ) * E ^ 2 := by
      calc _ ≤ ∑ _n ∈ S, E ^ 2 :=
            Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _)
              (hΛ n (mem_range.mp (mem_filter.mp hn).1)) 2
        _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hterm (by positivity)
  have hpt (χ : DirichletCharacter ℂ q) :
      (if good χ then
        ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0)) M L m‖ ^ 2
       else 0) ≤ 2 * ‖W χ‖ ^ 2 + if χ = 1 then 2 * (L : ℝ) ^ 2 else 0 := by
    by_cases hg : good χ
    · rw [ite_eq_left hg]
      by_cases hχ : χ = 1
      · simp only [hχ, ite_true]
        have hcenter : Gallagher.win (fun n => (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) - 1)
            M L m = W 1 - (S.card : ℂ) := by
          unfold W Gallagher.win
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one]
        rw [hcenter]
        have hnorm : ‖(S.card : ℂ)‖ ≤ L := by simpa using hS'
        have hsub := (norm_sub_le (W 1) (S.card : ℂ)).trans (add_le_add le_rfl hnorm)
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hsub 2
        nlinarith [sq_nonneg (‖W (1 : DirichletCharacter ℂ q)‖ - L)]
      · simp only [ite_eq_right hχ, sub_zero, add_zero]
        exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
    · rw [ite_eq_right hg]
      positivity
  calc _ ≤ P * ∑ χ, (2 * ‖W χ‖ ^ 2 + if χ = 1 then 2 * (L : ℝ) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hpt χ) hP
    _ = 2 * (P * ∑ χ, ‖W χ‖ ^ 2) + 2 * P * (L : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_right hPE (sq_nonneg (L : ℝ))
      have hqL : (L : ℝ) ≤ (q : ℝ) + L := by linarith [Nat.cast_nonneg (α := ℝ) q]
      have hqL0 := mul_le_mul_of_nonneg_right hqL (show 0 ≤ (L : ℝ) * E ^ 2 by positivity)
      nlinarith

example := centered_character_window_energy_le 6 4 5 2 (by decide) (fun _ => True)




/-- Perelli and Pintz 1993 page 48 equation 23, used in Perelli equation 25.
For the clipped ends, sum over characters before applying the coefficient
bound. The result has a factor L plus q after dividing by L squared. -/
theorem clipped_character_window_energy (M L q : ℕ) [NeZero q] (hqM : q ≤ M)
    (good : DirichletCharacter ℂ q → Prop) [DecidablePred good] :
    (∑ m ∈ range (M + L) \ Ico L M, (q : ℝ) / q.totient *
      ∑ χ : DirichletCharacter ℂ q, if good χ then
        ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0)) M L m‖ ^ 2
      else 0) ≤
        12 * ((q : ℝ) + L) * (L : ℝ) ^ 2 * (1 + Real.log M) ^ 2 := by
  let E := 1 + Real.log M
  have hm (m : ℕ) := centered_character_window_energy_le M L m q hqM good
  let S := range (M + L) \ Ico L M
  have hcnt : S.card ≤ 2 * L := by
    have hsub : Ico L M ⊆ range (M + L) := by
      intro m hm
      simp only [mem_Ico, mem_range] at hm ⊢
      omega
    dsimp [S]
    rw [Finset.card_sdiff_of_subset hsub, card_range, Nat.card_Ico]
    omega
  have hcnt' : (S.card : ℝ) ≤ 2 * L := by exact_mod_cast hcnt
  calc _ ≤ ∑ _m ∈ S, 6 * ((q : ℝ) + L) * L * E ^ 2 := Finset.sum_le_sum fun m _ => hm m
    _ = (S.card : ℝ) * (6 * ((q : ℝ) + L) * L * E ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (L : ℝ)) * (6 * ((q : ℝ) + L) * L * E ^ 2) :=
          mul_le_mul_of_nonneg_right hcnt' (by positivity)
    _ = _ := by dsimp only [E]; ring

example := clipped_character_window_energy 6 4 2 (by decide)
  (fun _ => True)



/-- Perelli and Pintz 1993 page 48 equation 23, used in Perelli equation 25.
At Farey orders at most the square root of N, moduli below the three eighths
cutoff have a logarithmic saving from the clipped windows alone. -/
theorem clipped_character_windows_log_saving (c A : ℝ) (hc : 0 < c) (_hA : 0 < A) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q] (Q : ℝ) (L : ℕ), 0 < Q → Q ≤ N ^ (1 / 2 : ℝ) →
        (q : ℝ) ≤ (⌊c * N⌋₊ + 1 : ℕ) ^ (3 / 8 : ℝ) → (L : ℝ) ≤ (q : ℝ) * Q / 2 →
      ∀ (good : DirichletCharacter ℂ q → Prop) [DecidablePred good],
        (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
          (∑ m ∈ range (⌊c * N⌋₊ + 1 + L) \ Ico L (⌊c * N⌋₊ + 1), (q : ℝ) / q.totient *
            ∑ χ : DirichletCharacter ℂ q, if good χ then
              ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0))
                (⌊c * N⌋₊ + 1) L m‖ ^ 2 else 0) ≤ C * N * Real.log N ^ (-A) := by
  let K := c + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := by linarith
  let G := 2 + Real.log K
  have hG : 0 < G := by dsimp [G]; linarith [Real.log_nonneg hK1]
  have h := (isLittleO_log_rpow_rpow_atTop (A + 2) (by norm_num : (0 : ℝ) < 1 / 8)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h
  let C := 18 * Real.pi ^ 2 * K ^ (3 / 8 : ℝ) * G ^ 2
  have hC : 0 < C := by dsimp [C]; positivity [Real.pi_pos]
  refine ⟨C, max 3 (max N₁ (Real.exp 1)), hC, le_max_left _ _, ?_⟩
  intro N hN q _ Q L hQ hQU hqM hL good _
  let M := ⌊c * N⌋₊ + 1
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hlogN : 1 ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      ((le_max_right N₁ (Real.exp 1)).trans ((le_max_right 3 _).trans hN))
  have hlogN0 : 0 < Real.log N := by linarith
  have hb := hN₁ N hN₁'
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hlogN0.le _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hb
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := by linarith
  have hMhi : (M : ℝ) ≤ K * N := by
    have hfl : (⌊c * N⌋₊ : ℝ) ≤ c * N := Nat.floor_le (by positivity)
    dsimp [M, K]
    push_cast
    nlinarith
  have hqM' : q ≤ M := by
    have hb : (M : ℝ) ^ (3 / 8 : ℝ) ≤ M := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (3 / 8 : ℝ) ≤ 1)
    exact_mod_cast hqM.trans hb
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqhi : (q : ℝ) ≤ K ^ (3 / 8 : ℝ) * N ^ (3 / 8 : ℝ) := by
    refine hqM.trans ((Real.rpow_le_rpow hM0.le hMhi (by norm_num)).trans_eq ?_)
    exact Real.mul_rpow hK.le hN0.le
  have hqu : (q : ℝ) ≤ K ^ (3 / 8 : ℝ) * N ^ (7 / 8 : ℝ) := by
    exact hqhi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      (by positivity))
  have hl : (L : ℝ) ≤ K ^ (3 / 8 : ℝ) * N ^ (7 / 8 : ℝ) / 2 := by
    calc (L : ℝ) ≤ (q : ℝ) * Q / 2 := hL
      _ ≤ (K ^ (3 / 8 : ℝ) * N ^ (3 / 8 : ℝ)) * N ^ (1 / 2 : ℝ) / 2 := by gcongr
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hN0]
        norm_num
  have hsum : (q : ℝ) + L ≤ 3 / 2 * K ^ (3 / 8 : ℝ) * N ^ (7 / 8 : ℝ) := by
    linarith
  have hlog : 1 + Real.log M ≤ G * Real.log N := by
    have hh := Real.log_le_log hM0 hMhi
    rw [Real.log_mul hK.ne' hN0.ne'] at hh
    have hGG : 1 + Real.log K ≤ (1 + Real.log K) * Real.log N :=
      le_mul_of_one_le_right (by positivity [Real.log_nonneg hK1]) hlogN
    dsimp [G]
    linarith
  have hLsq : (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) * (L : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hL 2
    have hqQ : 0 < (q : ℝ) * Q := mul_pos hq0 hQ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    norm_num [div_pow] at hpow
    nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4 * Real.pi ^ 2 by positivity)]
  have hbudget : N ^ (7 / 8 : ℝ) * Real.log N ^ (2 : ℕ) ≤ N * Real.log N ^ (-A) := by
    rw [Real.rpow_neg hlogN0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlogN0 _),
      mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hlogN0,
      show (↑(2 : ℕ) + A : ℝ) = A + 2 by ring]
    calc N ^ (7 / 8 : ℝ) * Real.log N ^ (A + 2) ≤ N ^ (7 / 8 : ℝ) * N ^ (1 / 8 : ℝ) := by gcongr
      _ = N := by rw [← Real.rpow_add hN0]; norm_num
  refine (mul_le_mul_of_nonneg_left (clipped_character_window_energy M L q hqM' good)
    (show 0 ≤ 4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2 by positivity)).trans ?_
  calc (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
        (12 * ((q : ℝ) + L) * (L : ℝ) ^ 2 * (1 + Real.log M) ^ 2) =
      ((4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) * (L : ℝ) ^ 2) *
        (12 * ((q : ℝ) + L) * (1 + Real.log M) ^ 2) := by ring
    _ ≤ Real.pi ^ 2 * (12 * (3 / 2 * K ^ (3 / 8 : ℝ) * N ^ (7 / 8 : ℝ)) *
        (G * Real.log N) ^ 2) := by
          have hh : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM]
          gcongr
    _ = C * (N ^ (7 / 8 : ℝ) * Real.log N ^ 2) := by dsimp [C]; ring
    _ ≤ C * N * Real.log N ^ (-A) := by
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left hbudget hC.le

example := clipped_character_windows_log_saving 1 1 (by norm_num) (by norm_num)



/-- Perelli and Pintz 1993 page 48 equations 23 and 24, used on Perelli page 485.
The initial part of the window integral has an arbitrary log saving when
its number of integer centers has a power saving. -/
theorem early_window_energy_log_saving (c A δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q] (Q : ℝ) (L K : ℕ), q ≤ ⌊c * N⌋₊ + 1 → 2 ≤ Q →
      (L : ℝ) ≤ (q : ℝ) * Q / 2 → (K : ℝ) ≤ N ^ (1 - δ) →
      ∀ (good : DirichletCharacter ℂ q → Prop) [DecidablePred good],
        (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
          (∑ m ∈ range K, (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q, if good χ then
            ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0))
              (⌊c * N⌋₊ + 1) L m‖ ^ 2 else 0) ≤ C * N * Real.log N ^ (-A) := by
  let G := 2 + Real.log (c + 1)
  have hG : 0 < G := by dsimp [G]; linarith [Real.log_nonneg (show 1 ≤ c + 1 by linarith)]
  let C := 12 * Real.pi ^ 2 * G ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 2) hδ).bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, max 3 (max X (Real.exp 1)), hC, le_max_left _ _, ?_⟩
  intro N hN q _ Q L K hqM hQ hL hK good _
  let M := ⌊c * N⌋₊ + 1
  have hN1 : 1 ≤ N := by linarith [(le_max_left 3 (max X (Real.exp 1))).trans hN]
  have hN0 : 0 < N := by linarith
  have hlogN : 1 ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      ((le_max_right X (Real.exp 1)).trans ((le_max_right 3 _).trans hN))
  have hlogN0 : 0 < Real.log N := by linarith
  have hb := hX N ((le_max_left X _).trans ((le_max_right 3 _).trans hN))
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hlogN0.le _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hb
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := by linarith
  have hMhi : (M : ℝ) ≤ (c + 1) * N := by
    have hfl : (⌊c * N⌋₊ : ℝ) ≤ c * N := Nat.floor_le (by positivity)
    dsimp [M]
    push_cast
    nlinarith
  have hlog : 1 + Real.log M ≤ G * Real.log N := by
    have hl := Real.log_le_log hM0 hMhi
    rw [Real.log_mul (by positivity : c + 1 ≠ 0) hN0.ne'] at hl
    have hh := le_mul_of_one_le_right (show 0 ≤ 1 + Real.log (c + 1) by
      linarith [Real.log_nonneg (show 1 ≤ c + 1 by linarith)]) hlogN
    dsimp only [G]
    linarith
  have hE0 : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM]
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hQ0 : 0 < Q := by linarith
  have hqL : (q : ℝ) + L ≤ (q : ℝ) * Q := by nlinarith
  let W (m : ℕ) := (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q, if good χ then
    ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0)) M L m‖ ^ 2
    else 0
  let P := 4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2
  have hper (m : ℕ) : P * W m ≤ C * Real.log N ^ 2 := by
    have h := centered_character_window_energy_le M L m q hqM good
    calc P * W m ≤ P * (6 * ((q : ℝ) + L) * L * (1 + Real.log M) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by dsimp [P]; positivity)
      _ ≤ P * (6 * ((q : ℝ) * Q) * ((q : ℝ) * Q / 2) * (G * Real.log N) ^ 2) := by gcongr
      _ = _ := by dsimp [P, C]; field_simp; ring
  have hbudget : N ^ (1 - δ) * Real.log N ^ (2 : ℕ) ≤ N * Real.log N ^ (-A) := by
    rw [Real.rpow_neg hlogN0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlogN0 _),
      mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hlogN0,
      show (↑(2 : ℕ) + A : ℝ) = A + 2 by ring]
    calc N ^ (1 - δ) * Real.log N ^ (A + 2) ≤ N ^ (1 - δ) * N ^ δ := by gcongr
      _ = N := by rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
  change P * ∑ m ∈ range K, W m ≤ _
  rw [Finset.mul_sum]
  calc _ ≤ ∑ _m ∈ range K, C * Real.log N ^ 2 := Finset.sum_le_sum fun m _ => hper m
    _ = C * ((K : ℝ) * Real.log N ^ 2) := by simp [mul_comm, mul_assoc]
    _ ≤ C * (N ^ (1 - δ) * Real.log N ^ 2) := by gcongr
    _ ≤ C * (N * Real.log N ^ (-A)) := mul_le_mul_of_nonneg_left hbudget hC.le
    _ = _ := by ring

example := early_window_energy_log_saving 1 1 (1 / 8) (by norm_num) (by norm_num)


/-- Perelli and Pintz 1993 page 48 equations 22 and 25. A uniform squared
truncation error of log size is absorbed by the Gallagher normalization
when the order Q has a positive power lower bound. -/
theorem normalized_truncation_error_log_saving (c K A δ : ℝ)
    (hc : 0 < c) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ q Q : ℝ, 1 ≤ q → N ^ δ ≤ Q →
      (4 * Real.pi ^ 2 / (q * Q) ^ 2) *
        (2 * q * (c * N) * (K * Real.log N ^ 2) ^ 2) ≤
          (8 * Real.pi ^ 2 * c * K ^ 2) * N * Real.log N ^ (-A) := by
  have hlim := (isLittleO_log_rpow_rpow_atTop (A + 4) (show 0 < 2 * δ by positivity)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hlim] with N hN hb
  intro q Q hq hQ
  have hN0 := zero_lt_one.trans hN
  have hL := Real.log_pos hN
  have hq0 := zero_lt_one.trans_le hq
  have hQ0 := (Real.rpow_pos_of_pos hN0 δ).trans_le hQ
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hb
  have hscale : N ^ (2 * δ) ≤ q * Q ^ 2 := by
    calc N ^ (2 * δ) = (N ^ δ) ^ (2 : ℕ) := by
          rw [← Real.rpow_mul_natCast hN0.le]
          congr 1
          push_cast
          ring
      _ ≤ Q ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hQ 2
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hq
  have hratio : Real.log N ^ (4 : ℕ) / (q * Q ^ 2) ≤ Real.log N ^ (-A) := by
    apply (div_le_iff₀ (by positivity : 0 < q * Q ^ 2)).2
    rw [Real.rpow_neg hL.le, mul_comm, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hL _), ← Real.rpow_natCast, ← Real.rpow_add hL,
      show (↑(4 : ℕ) + A : ℝ) = A + 4 by ring]
    exact hb.trans hscale
  calc
    _ = (8 * Real.pi ^ 2 * c * K ^ 2 * N) * (Real.log N ^ (4 : ℕ) / (q * Q ^ 2)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

example := normalized_truncation_error_log_saving 1 1 1 (1 / 6) (by norm_num) (by norm_num) (by norm_num)


/-- Perelli and Pintz 1993 page 48 equations 22 to 25. The contribution
of a uniform explicit formula error to the sum of squared character windows
costs one factor of the modulus after the totient normalization. -/
theorem character_endpoint_error_energy (q : ℕ) [NeZero q] (K : Finset ℕ)
    (W U : ℕ → DirichletCharacter ℂ q → ℂ) (E : ℝ)
    (h : ∀ m ∈ K, ∀ χ, ‖W m χ + U m χ‖ ≤ E) :
    ((q : ℝ) / q.totient) * (∑ m ∈ K, ∑ χ : DirichletCharacter ℂ q, ‖W m χ‖ ^ 2) ≤
      2 * ((q : ℝ) / q.totient) * (∑ m ∈ K, ∑ χ : DirichletCharacter ℂ q, ‖U m χ‖ ^ 2) +
        2 * (q : ℝ) * (K.card : ℝ) * E ^ 2 := by
  have hterm (m : ℕ) (hm : m ∈ K) (χ : DirichletCharacter ℂ q) :
      ‖W m χ‖ ^ 2 ≤ 2 * ‖U m χ‖ ^ 2 + 2 * E ^ 2 := by
    have htriangle := norm_sub_le (W m χ + U m χ) (U m χ)
    rw [add_sub_cancel_right] at htriangle
    have hnorm := htriangle.trans (add_le_add (h m hm χ) le_rfl)
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hsquare, sq_nonneg (E - ‖U m χ‖)]
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun χ _ => hterm m hm χ)))
    (show 0 ≤ (q : ℝ) / q.totient by positivity)).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, hcard]
  field_simp

example := character_endpoint_error_energy 1 {0} (fun _ _ => 0) (fun _ _ => 0) 0
  (by simp)

end LeanLab.Perelli1996.CharacterEdges784
