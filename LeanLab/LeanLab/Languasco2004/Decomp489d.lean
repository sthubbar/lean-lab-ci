/-
PP1993 page 44 display 3: separate prime weights from the Fourier operator.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
The weighted short interval estimate is a derived Brun Titchmarsh input.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp489g
import LeanLab.PNTSieve.BrunTitchmarsh

namespace LeanLab.Languasco2004.Decomp489d
open Finset Real MeasureTheory Decomp279b Decomp413a
open scoped ArithmeticFunction.vonMangoldt
noncomputable section


private lemma card_le_of_gap_d489xr {s : Finset ℕ} {A B d : ℕ} (hd : 0 < d)
    (hA : ∀ x ∈ s, A ≤ x) (hB : ∀ x ∈ s, x ≤ B)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, x < y → x + d ≤ y) :
    s.card ≤ (B - A) / d + 1 := by
  classical
  let f : ℕ → ℕ := fun x => (x - A) / d
  have hmap : ∀ x ∈ s, f x ∈ Finset.range ((B - A) / d + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have hxA : A ≤ x := hA x hx
    have hxB : x ≤ B := hB x hx
    have hsub : x - A ≤ B - A := Nat.sub_le_sub_right hxB A
    have hdiv : (x - A) / d ≤ (B - A) / d := Nat.div_le_div_right hsub
    dsimp [f]
    omega
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hxy' : x + d ≤ y := hgap x hx y hy hlt
      have hxA : A ≤ x := hA x hx
      have hsub : x - A + d ≤ y - A := by omega
      have hdiv : (x - A + d) / d ≤ (y - A) / d := Nat.div_le_div_right hsub
      have heq : (x - A + d) / d = (x - A) / d + 1 := by
        have h1 : x - A + d = (x - A) + 1 * d := by ring
        rw [h1]
        exact Nat.add_mul_div_right (x - A) 1 hd
      dsimp [f] at hxy
      omega
    · have hxy' : y + d ≤ x := hgap y hy x hx hgt
      have hyA : A ≤ y := hA y hy
      have hsub : y - A + d ≤ x - A := by omega
      have hdiv : (y - A + d) / d ≤ (x - A) / d := Nat.div_le_div_right hsub
      have heq : (y - A + d) / d = (y - A) / d + 1 := by
        have h1 : y - A + d = (y - A) + 1 * d := by ring
        rw [h1]
        exact Nat.add_mul_div_right (y - A) 1 hd
      dsimp [f] at hxy
      omega
  simpa using Finset.card_le_card_of_injOn f hmap hinj

private lemma pow_gap_d489xr (p k : ℕ) (hk : 2 ≤ k) :
    p ^ k + p ^ (k - 1) ≤ (p + 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hle : p ^ j ≤ (p + 1) ^ j :=
    pow_le_pow_left₀ (Nat.zero_le p) (Nat.le_succ p) j
  calc p ^ (j + 1) + p ^ j
      = (p + 1) * p ^ j := by rw [pow_succ]; ring
    _ ≤ (p + 1) * (p + 1) ^ j := Nat.mul_le_mul_left _ hle
    _ = (p + 1) ^ (j + 1) := by rw [pow_succ]; ring

private lemma log_le_eight_div_eps_mul_rpow_d489xr {N ε : ℝ}
    (hN : 0 ≤ N) (hε : 0 < ε) :
    Real.log N ≤ (8 / ε) * N ^ (ε / 8) := by
  have h := Real.log_le_rpow_div hN (show (0 : ℝ) < ε / 8 by positivity)
  have heq : (8 : ℝ) / ε = 1 / (ε / 8) := by field_simp [hε.ne']
  rw [heq]
  calc Real.log N ≤ N ^ (ε / 8) / (ε / 8) := h
    _ = (1 / (ε / 8)) * N ^ (ε / 8) := by ring

private lemma prime_power_gap_d489xr {N Y : ℝ} {p k : ℕ}
    (hN : 16 ≤ N) (hYhalf : Y ≤ N / 2)
    (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : p ^ k ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊) :
    ⌈Real.sqrt N / 2⌉₊ ≤ p ^ (k - 1) := by
  have hNpos : 0 < N := by linarith
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpk_le_N : ((p ^ k : ℕ) : ℝ) ≤ N := by
    have h1 : ((p ^ k : ℕ) : ℝ) ≤ (⌊N⌋₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hpk).2
    exact h1.trans (Nat.floor_le hNpos.le)
  have hp_sq_le : (p : ℝ) ^ 2 ≤ N := by
    have h2 : p ^ 2 ≤ p ^ k := pow_le_pow_right₀ hp.one_lt.le hk
    have h2' : ((p ^ 2 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h2
    calc (p : ℝ) ^ 2 = ((p ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((p ^ k : ℕ) : ℝ) := h2'
      _ ≤ N := hpk_le_N
  have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hp_sq_le
  have hpk_gt : N / 2 < ((p ^ k : ℕ) : ℝ) := by
    have hlo : ⌊N - Y⌋₊ < p ^ k := (Finset.mem_Ioc.mp hpk).1
    have h1 : N - Y < (⌊N - Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (N - Y)
    have h2 : ((⌊N - Y⌋₊ : ℝ) + 1) ≤ ((p ^ k : ℕ) : ℝ) := by
      have hnat : ⌊N - Y⌋₊ + 1 ≤ p ^ k := by omega
      exact_mod_cast hnat
    linarith
  have hk1 : 1 ≤ k := by omega
  have hpow_eq : ((p ^ k : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, pow_succ]
    push_cast
    ring
  have hdiv_le : (N / 2) / (p : ℝ) ≤ (p : ℝ) ^ (k - 1) := by
    rw [div_le_iff₀ hp_pos]
    calc N / 2 ≤ ((p ^ k : ℕ) : ℝ) := hpk_gt.le
      _ = (p : ℝ) * (p : ℝ) ^ (k - 1) := hpow_eq
      _ = (p : ℝ) ^ (k - 1) * (p : ℝ) := by ring
  have hdiv_ge : (N / 2) / Real.sqrt N ≤ (N / 2) / (p : ℝ) := by
    have hsqrtpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    rw [div_le_div_iff₀ hsqrtpos hp_pos]
    exact mul_le_mul_of_nonneg_left hp_le_sqrt (by linarith)
  have hsimp : (N / 2) / Real.sqrt N = Real.sqrt N / 2 := by
    have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp [hs]
    nlinarith [Real.sq_sqrt hNpos.le]
  have hsq_le : Real.sqrt N / 2 ≤ (p : ℝ) ^ (k - 1) := by linarith
  have hpcast : ((p ^ (k - 1) : ℕ) : ℝ) = (p : ℝ) ^ (k - 1) := by push_cast; rfl
  have hceil_le : ⌈Real.sqrt N / 2⌉₊ ≤ p ^ (k - 1) := by
    rw [Nat.ceil_le, hpcast]
    exact hsq_le
  exact hceil_le

private lemma prime_pow_set_card_d489xr {N Y : ℝ} {k : ℕ}
    (hN : 16 ≤ N) (hYhalf : Y ≤ N / 2) (hk : 2 ≤ k) (hYpos : 0 < Y)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ^ k ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊) :
    (P.card : ℝ) ≤ 2 * Y / Real.sqrt N + 1 := by
  classical
  have hNpos : 0 < N := by linarith
  have hsqrtpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  set B0 : ℕ := ⌊N⌋₊ with hB0def
  set A0 : ℕ := ⌊N - Y⌋₊ + 1 with hA0def
  set d : ℕ := ⌈Real.sqrt N / 2⌉₊ with hddef
  set Q : Finset ℕ := P.image (fun p => p ^ k) with hQdef
  have hdpos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt N / 2) (Nat.le_ceil _)
    exact_mod_cast this
  have hQcard : Q.card = P.card := by
    rw [hQdef]
    exact Finset.card_image_of_injective P (Nat.pow_left_injective (by omega : k ≠ 0))
  have hA : ∀ x ∈ Q, A0 ≤ x := by
    intro x hx
    rw [hQdef, Finset.mem_image] at hx
    obtain ⟨p, hpP, rfl⟩ := hx
    have hpki := (hP p hpP).2
    have hlo : ⌊N - Y⌋₊ < p ^ k := (Finset.mem_Ioc.mp hpki).1
    rw [hA0def]
    omega
  have hB : ∀ x ∈ Q, x ≤ B0 := by
    intro x hx
    rw [hQdef, Finset.mem_image] at hx
    obtain ⟨p, hpP, rfl⟩ := hx
    exact (Finset.mem_Ioc.mp (hP p hpP).2).2
  have hgap : ∀ x ∈ Q, ∀ y ∈ Q, x < y → x + d ≤ y := by
    intro x hx y hy hxy
    rw [hQdef, Finset.mem_image] at hx hy
    obtain ⟨p, hpP, rfl⟩ := hx
    obtain ⟨q, hqP, rfl⟩ := hy
    have hpq : p < q := by
      by_contra hnot
      have hqp : q ≤ p := by omega
      have hle : q ^ k ≤ p ^ k := pow_le_pow_left₀ (Nat.zero_le q) hqp k
      omega
    have hpq1 : p + 1 ≤ q := by omega
    have hstep1 : p ^ k + p ^ (k - 1) ≤ (p + 1) ^ k := pow_gap_d489xr p k hk
    have hgapd : d ≤ p ^ (k - 1) :=
      prime_power_gap_d489xr hN hYhalf (hP p hpP).1 hk (hP p hpP).2
    have hstep2 : (p + 1) ^ k ≤ q ^ k :=
      pow_le_pow_left₀ (Nat.zero_le (p + 1)) hpq1 k
    omega
  have hcard_nat : Q.card ≤ (B0 - A0) / d + 1 :=
    card_le_of_gap_d489xr hdpos hA hB hgap
  have hBA : ((B0 - A0 : ℕ) : ℝ) ≤ Y := by
    by_cases hAB : A0 ≤ B0
    · rw [Nat.cast_sub hAB]
      have h1 : (B0 : ℝ) ≤ N := Nat.floor_le hNpos.le
      have h2 : N - Y < (⌊N - Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (N - Y)
      have hA0c : (A0 : ℝ) = (⌊N - Y⌋₊ : ℝ) + 1 := by
        rw [hA0def]
        push_cast
        ring
      rw [hA0c]
      linarith
    · have hzero : B0 - A0 = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hzero]
      simp
      linarith
  have hdposR : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hd_ge : Real.sqrt N / 2 ≤ (d : ℝ) := by
    exact Nat.le_ceil (Real.sqrt N / 2)
  have hinv : (1 : ℝ) / (d : ℝ) ≤ 2 / Real.sqrt N := by
    rw [div_le_div_iff₀ hdposR hsqrtpos]
    nlinarith [hd_ge]
  have hcardR1 : (Q.card : ℝ) ≤ ((B0 - A0 : ℕ) : ℝ) / (d : ℝ) + 1 := by
    have hc : (Q.card : ℝ) ≤ (((B0 - A0) / d + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    have hadd : (((B0 - A0) / d + 1 : ℕ) : ℝ) = (((B0 - A0) / d : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hadd] at hc
    have hdiv : (((B0 - A0) / d : ℕ) : ℝ) ≤ ((B0 - A0 : ℕ) : ℝ) / (d : ℝ) :=
      Nat.cast_div_le
    linarith
  have hcardR2 : ((B0 - A0 : ℕ) : ℝ) / (d : ℝ) ≤ Y / (d : ℝ) := by
    exact div_le_div_of_nonneg_right hBA hdposR.le
  have hYdiv : Y / (d : ℝ) ≤ 2 * Y / Real.sqrt N := by
    calc Y / (d : ℝ) = Y * (1 / (d : ℝ)) := by ring
      _ ≤ Y * (2 / Real.sqrt N) := mul_le_mul_of_nonneg_left hinv hYpos.le
      _ = 2 * Y / Real.sqrt N := by ring
  have hres : (Q.card : ℝ) ≤ 2 * Y / Real.sqrt N + 1 := by linarith
  rwa [hQcard] at hres

/-- LEAF. Page 44 display 3 cites Brun Titchmarsh without printing its
statement. This is the derived short interval Mangoldt form needed here.
It must be checked against the cited source before its admission is removed. -/
theorem short_mangoldt_input :
  ∀ ε : ℝ, 0 < ε → ∃ C N₀ : ℝ, 0 < C ∧ ∀ N Y : ℝ,
    N₀ ≤ N → N ^ ε ≤ Y → Y ≤ N →
      (∑ n ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, Λ n) ≤ C * Y := by
  intro ε hε
  let C : ℝ := 1 + 2 * (Real.log 4 + 4) + 10000 / ε +
    1000 / Real.log 2 + 1000 / (ε ^ 2 * Real.log 2)
  refine ⟨C, 16, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro N Y hN hYε hYN
    have hNpos : 0 < N := by linarith
    have hN1 : 1 ≤ N := by linarith
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
    have hYpos : 0 < Y :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos ε) hYε
    have hYnonneg : 0 ≤ Y := hYpos.le
    by_cases hεle : ε ≤ 1
    · by_cases hYhalf : Y ≤ N / 2
      · -- main short-interval case
        have hx : 0 < N - Y := by linarith
        have hsqrtpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
        let S : Finset ℕ := Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊
        have hsplit_sum :
            ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
              (∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n) +
              (∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) := by
          rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n.Prime)]
        have hzgt1 : 1 < N ^ (ε / 2) := Real.one_lt_rpow (by linarith) (by positivity)
        have hzlog : Real.log (N ^ (ε / 2)) = (ε / 2) * Real.log N :=
          Real.log_rpow hNpos (ε / 2)
        have hsub : S.filter Nat.Prime ⊆
            (Finset.Icc ⌈N - Y⌉₊ ⌊N⌋₊).filter Nat.Prime := by
          intro n hn
          dsimp [S] at hn ⊢
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
          obtain ⟨⟨hlo, hhi⟩, hp⟩ := hn
          have hxle : N - Y ≤ (n : ℝ) := by
            have h1 : N - Y < (⌊N - Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (N - Y)
            have h2 : ((⌊N - Y⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by
              have hnat : ⌊N - Y⌋₊ + 1 ≤ n := by omega
              exact_mod_cast hnat
            linarith
          have hceil : ⌈N - Y⌉₊ ≤ n := Nat.ceil_le.mpr hxle
          exact ⟨⟨hceil, hhi⟩, hp⟩
        have hbt := LeanLab.PNTSieve.BrunTitchmarsh.primesBetween_le
          (N - Y) Y (N ^ (ε / 2)) hx hYpos hzgt1
        have hcard_le_real : ((S.filter Nat.Prime).card : ℝ) ≤
            2 * Y / Real.log (N ^ (ε / 2)) +
              6 * N ^ (ε / 2) * (1 + Real.log (N ^ (ε / 2))) ^ 3 := by
          have h1nat : (S.filter Nat.Prime).card ≤
              LeanLab.PNTSieve.BrunTitchmarsh.primesBetween (N - Y) ((N - Y) + Y) := by
            rw [show (N - Y) + Y = N by ring]
            dsimp [LeanLab.PNTSieve.BrunTitchmarsh.primesBetween]
            exact Finset.card_le_card (by simpa [S] using hsub)
          have h1 : ((S.filter Nat.Prime).card : ℝ) ≤
              ((LeanLab.PNTSieve.BrunTitchmarsh.primesBetween
                (N - Y) ((N - Y) + Y)) : ℝ) := by exact_mod_cast h1nat
          exact h1.trans hbt
        have hprime_main : ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n ≤
            Real.log N * (2 * Y / Real.log (N ^ (ε / 2)) +
              6 * N ^ (ε / 2) * (1 + Real.log (N ^ (ε / 2))) ^ 3) := by
          calc ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n
              = ∑ n ∈ S.filter Nat.Prime, Real.log (n : ℝ) := by
                  apply Finset.sum_congr rfl
                  intro n hn
                  exact ArithmeticFunction.vonMangoldt_apply_prime
                    (Finset.mem_filter.mp hn).2
            _ ≤ ∑ n ∈ S.filter Nat.Prime, Real.log N := by
                  apply Finset.sum_le_sum
                  intro n hn
                  have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
                  have hhi : n ≤ ⌊N⌋₊ := (Finset.mem_Ioc.mp hnS).2
                  have hnle : (n : ℝ) ≤ N :=
                    (by exact_mod_cast hhi : (n : ℝ) ≤ (⌊N⌋₊ : ℝ)).trans
                      (Nat.floor_le hNpos.le)
                  have hnpos : 0 < (n : ℝ) := by
                    have hn1 : 1 ≤ n := by
                      have hlo := (Finset.mem_Ioc.mp hnS).1
                      omega
                    exact_mod_cast hn1
                  exact Real.log_le_log hnpos hnle
            _ = Real.log N * ((S.filter Nat.Prime).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  ring
            _ ≤ Real.log N * (2 * Y / Real.log (N ^ (ε / 2)) +
                  6 * N ^ (ε / 2) * (1 + Real.log (N ^ (ε / 2))) ^ 3) :=
                  mul_le_mul_of_nonneg_left hcard_le_real (Real.log_nonneg hN1)
        have hprime_final : ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n ≤
            4 / ε * Y + 6 * Real.log N * N ^ (ε / 2) *
              (1 + (ε / 2) * Real.log N) ^ 3 := by
          rw [hzlog] at hprime_main
          calc ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n
              ≤ Real.log N * (2 * Y / ((ε / 2) * Real.log N) +
                  6 * N ^ (ε / 2) * (1 + (ε / 2) * Real.log N) ^ 3) := hprime_main
            _ = 4 / ε * Y + 6 * Real.log N * N ^ (ε / 2) *
                  (1 + (ε / 2) * Real.log N) ^ 3 := by
                  have hLne : Real.log N ≠ 0 := hLpos.ne'
                  field_simp [hε.ne', hLne]
                  all_goals ring
        let P0 : ℝ := N ^ (ε / 8)
        have hP0pos : 0 < P0 := by dsimp [P0]; positivity
        have hP0ge1 : 1 ≤ P0 := by
          dsimp [P0]
          exact Real.one_le_rpow hN1 (by positivity)
        have hLbd : Real.log N ≤ (8 / ε) * P0 := by
          dsimp [P0]
          exact log_le_eight_div_eps_mul_rpow_d489xr hNpos.le hε
        have h1plus : 1 + (ε / 2) * Real.log N ≤ 5 * P0 := by
          have hmul : (ε / 2) * Real.log N ≤ (ε / 2) * ((8 / ε) * P0) :=
            mul_le_mul_of_nonneg_left hLbd (by positivity)
          have hsimp : (ε / 2) * ((8 / ε) * P0) = 4 * P0 := by
            field_simp [hε.ne']; all_goals ring
          linarith
        have herr_le : 6 * Real.log N * N ^ (ε / 2) *
              (1 + (ε / 2) * Real.log N) ^ 3 ≤ (6000 / ε) * Y := by
          have hzP : N ^ (ε / 2) = P0 ^ 4 := by
            dsimp [P0]
            rw [← Real.rpow_mul_natCast hNpos.le (ε / 8) 4]
            congr 1
            ring
          have hpow8 : P0 ^ 8 = N ^ ε := by
            dsimp [P0]
            rw [← Real.rpow_mul_natCast hNpos.le (ε / 8) 8]
            congr 1
            ring
          have hpow_bd : (1 + (ε / 2) * Real.log N) ^ 3 ≤ (5 * P0) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1plus 3
          have hstep : 6 * Real.log N * N ^ (ε / 2) *
                (1 + (ε / 2) * Real.log N) ^ 3 ≤
              6 * ((8 / ε) * P0) * (P0 ^ 4) * (5 * P0) ^ 3 := by
            rw [hzP]
            gcongr
          have hRHS : 6 * ((8 / ε) * P0) * (P0 ^ 4) * (5 * P0) ^ 3 =
              (6000 / ε) * P0 ^ 8 := by
            field_simp [hε.ne']; all_goals ring
          have hYle : P0 ^ 8 ≤ Y := by rw [hpow8]; exact hYε
          have hcoefpos : 0 ≤ 6000 / ε := by positivity
          calc 6 * Real.log N * N ^ (ε / 2) * (1 + (ε / 2) * Real.log N) ^ 3
              ≤ 6 * ((8 / ε) * P0) * (P0 ^ 4) * (5 * P0) ^ 3 := hstep
            _ = (6000 / ε) * P0 ^ 8 := hRHS
            _ ≤ (6000 / ε) * Y := mul_le_mul_of_nonneg_left hYle hcoefpos
        have hprime_final2 : ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n ≤
            4 / ε * Y + (6000 / ε) * Y := by linarith
        let T : Finset ℕ := (S.filter (fun n : ℕ => ¬ n.Prime)).filter IsPrimePow
        have hnonprime_le : ∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime),
              ArithmeticFunction.vonMangoldt n ≤ Real.log N * (T.card : ℝ) := by
          calc ∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime), ArithmeticFunction.vonMangoldt n
              ≤ ∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime),
                  (if IsPrimePow n then Real.log N else 0) := by
                  apply Finset.sum_le_sum
                  intro n hn
                  have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
                  by_cases hpp : IsPrimePow n
                  · rw [if_pos hpp]
                    have hhi : n ≤ ⌊N⌋₊ := (Finset.mem_Ioc.mp hnS).2
                    have hnle : (n : ℝ) ≤ N :=
                      (by exact_mod_cast hhi : (n : ℝ) ≤ (⌊N⌋₊ : ℝ)).trans
                        (Nat.floor_le hNpos.le)
                    have hnpos : 0 < (n : ℝ) := by
                      have hn1 : 1 ≤ n := by
                        have hlo := (Finset.mem_Ioc.mp hnS).1
                        omega
                      exact_mod_cast hn1
                    exact ArithmeticFunction.vonMangoldt_le_log.trans
                      (Real.log_le_log hnpos hnle)
                  · rw [if_neg hpp]
                    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
            _ = Real.log N * (T.card : ℝ) := by
                  have h1 : (∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime),
                        (if IsPrimePow n then Real.log N else 0)) =
                      Real.log N * (∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime),
                        (if IsPrimePow n then (1 : ℝ) else 0)) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro n hn
                    split_ifs <;> ring
                  rw [h1]
                  have h2 : (∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime),
                        (if IsPrimePow n then (1 : ℝ) else 0)) =
                      (((S.filter (fun n : ℕ => ¬ n.Prime)).filter IsPrimePow).card : ℝ) := by
                    rw [Finset.sum_boole]
                  rw [h2]
        let K : ℕ := Nat.log 2 ⌊N⌋₊
        let PK : ℕ → Finset ℕ := fun k =>
          (Finset.Icc 1 (Nat.sqrt ⌊N⌋₊)).filter (fun p => p.Prime ∧ p ^ k ∈ S)
        have hTsub : T ⊆ (Finset.Icc 2 K).biUnion
            (fun k => (PK k).image (fun p => p ^ k)) := by
          intro n hnT
          dsimp [T] at hnT
          rw [Finset.mem_filter] at hnT
          obtain ⟨hn_np, hpp⟩ := hnT
          rw [Finset.mem_filter] at hn_np
          obtain ⟨hnS, hnpr⟩ := hn_np
          obtain ⟨k, hkle, hkpos, heq⟩ :=
            (isPrimePow_nat_iff_bounded_log_minFac n).mp hpp
          have hnne : n ≠ 1 := by
            have h2 := hpp.two_le
            omega
          have hk2 : 2 ≤ k := by
            rcases eq_or_ne k 1 with hk1 | hk1
            · exfalso
              apply hnpr
              rw [heq, hk1, pow_one]
              exact Nat.minFac_prime hnne
            · omega
          have hkK : k ≤ K := by
            dsimp [K]
            exact hkle.trans (Nat.log_mono_right (Finset.mem_Ioc.mp hnS).2)
          have hpprime : n.minFac.Prime := Nat.minFac_prime hnne
          have hpkS : n.minFac ^ k ∈ S := by rw [← heq]; exact hnS
          have hp_le_sqrt : n.minFac ≤ Nat.sqrt ⌊N⌋₊ := by
            rw [Nat.le_sqrt]
            calc n.minFac * n.minFac = n.minFac ^ 2 := by ring
              _ ≤ n.minFac ^ k := pow_le_pow_right₀ hpprime.one_lt.le hk2
              _ = n := heq.symm
              _ ≤ ⌊N⌋₊ := (Finset.mem_Ioc.mp hnS).2
          have hmemPK : n.minFac ∈ PK k := by
            dsimp [PK]
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hpprime.one_lt.le, hp_le_sqrt⟩, hpprime, hpkS⟩
          rw [Finset.mem_biUnion]
          refine ⟨k, ?_, ?_⟩
          · rw [Finset.mem_Icc]
            exact ⟨hk2, hkK⟩
          · rw [Finset.mem_image]
            exact ⟨n.minFac, hmemPK, heq.symm⟩
        have hTcard_nat : T.card ≤ ∑ k ∈ Finset.Icc 2 K, (PK k).card := by
          calc T.card ≤ ((Finset.Icc 2 K).biUnion
                (fun k => (PK k).image (fun p => p ^ k))).card :=
                Finset.card_le_card hTsub
            _ ≤ ∑ k ∈ Finset.Icc 2 K, ((PK k).image (fun p => p ^ k)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ k ∈ Finset.Icc 2 K, (PK k).card := by
                apply Finset.sum_le_sum
                intro k hk
                exact Finset.card_image_le
        have hPKcard : ∀ k ∈ Finset.Icc 2 K,
            ((PK k).card : ℝ) ≤ 2 * Y / Real.sqrt N + 1 := by
          intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          exact prime_pow_set_card_d489xr hN hYhalf hk2 hYpos (PK k)
            (by
              intro p hp
              dsimp [PK] at hp
              exact (Finset.mem_filter.mp hp).2)
        have hIcccard : ((Finset.Icc 2 K).card : ℝ) ≤ (K : ℝ) + 1 := by
          have hle : (Finset.Icc 2 K).card ≤ K + 1 := by
            calc (Finset.Icc 2 K).card ≤ (Finset.range (K + 1)).card := by
                  apply Finset.card_le_card
                  intro n hn
                  rw [Finset.mem_Icc] at hn
                  rw [Finset.mem_range]
                  omega
              _ = K + 1 := Finset.card_range (K + 1)
          exact_mod_cast hle
        have hTcard_lt : (T.card : ℝ) ≤
            ((K : ℝ) + 1) * (2 * Y / Real.sqrt N + 1) := by
          have h1 : (T.card : ℝ) ≤ ((∑ k ∈ Finset.Icc 2 K, (PK k).card : ℕ) : ℝ) := by
            exact_mod_cast hTcard_nat
          have h2 : ((∑ k ∈ Finset.Icc 2 K, (PK k).card : ℕ) : ℝ) =
              ∑ k ∈ Finset.Icc 2 K, ((PK k).card : ℝ) := by
            push_cast
            rfl
          have h3 : ∑ k ∈ Finset.Icc 2 K, ((PK k).card : ℝ) ≤
              ∑ k ∈ Finset.Icc 2 K, (2 * Y / Real.sqrt N + 1) :=
            Finset.sum_le_sum hPKcard
          have h4 : ∑ k ∈ Finset.Icc 2 K, (2 * Y / Real.sqrt N + 1) =
              ((Finset.Icc 2 K).card : ℝ) * (2 * Y / Real.sqrt N + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          have h5 : ((Finset.Icc 2 K).card : ℝ) * (2 * Y / Real.sqrt N + 1) ≤
              ((K : ℝ) + 1) * (2 * Y / Real.sqrt N + 1) := by
            have hnn : 0 ≤ 2 * Y / Real.sqrt N + 1 := by positivity
            exact mul_le_mul_of_nonneg_right hIcccard hnn
          rw [h2] at h1
          linarith
        have hK_le : (K : ℝ) ≤ Real.log N / Real.log 2 := by
          have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hB0ne : ⌊N⌋₊ ≠ 0 := by
            have hB0ge : 16 ≤ ⌊N⌋₊ := by
              rw [Nat.le_floor_iff (by linarith)]
              exact hN
            omega
          have hpow2 : 2 ^ K ≤ ⌊N⌋₊ := Nat.pow_log_le_self 2 hB0ne
          have hpow2R : (2 : ℝ) ^ K ≤ N := by
            have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast hpow2
            have h2 : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
            have h3 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hNpos.le
            linarith
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) hpow2R
          rw [Real.log_pow] at hlog
          rw [le_div_iff₀ hlog2pos]
          exact hlog
        have hL2_le_sqrt : (Real.log N) ^ 2 ≤ 16 * Real.sqrt N := by
          have h := Real.log_le_rpow_div hNpos.le (show (0 : ℝ) < 1 / 4 by norm_num)
          have hL4 : Real.log N ≤ 4 * N ^ ((1 : ℝ) / 4) := by
            calc Real.log N ≤ N ^ ((1 : ℝ) / 4) / (1 / 4) := h
              _ = 4 * N ^ ((1 : ℝ) / 4) := by ring
          have hsq : (Real.log N) ^ 2 ≤ (4 * N ^ ((1 : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hN1) hL4 2
          have heq : (4 * N ^ ((1 : ℝ) / 4)) ^ 2 = 16 * Real.sqrt N := by
            have hr : (N ^ ((1 : ℝ) / 4)) ^ 2 = N ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_mul_natCast hNpos.le ((1 : ℝ) / 4) 2]
              congr 1
              norm_num
            have hs : N ^ ((1 : ℝ) / 2) = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
            rw [mul_pow, hr, hs]
            norm_num
          rw [heq] at hsq
          exact hsq
        have hP0_sq_le_Y : P0 ^ 2 ≤ Y := by
          have hP0sq : P0 ^ 2 = N ^ (ε / 4) := by
            dsimp [P0]
            rw [← Real.rpow_mul_natCast hNpos.le (ε / 8) 2]
            congr 1
            ring
          rw [hP0sq]
          have hle1 : N ^ (ε / 4) ≤ N ^ ε :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          exact hle1.trans hYε
        have hL2_le_epsY : (Real.log N) ^ 2 ≤ (64 / ε ^ 2) * Y := by
          have hsq : (Real.log N) ^ 2 ≤ ((8 / ε) * P0) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hN1) hLbd 2
          have heq : ((8 / ε) * P0) ^ 2 = (64 / ε ^ 2) * P0 ^ 2 := by
            field_simp [hε.ne']; all_goals ring
          rw [heq] at hsq
          have hmul : (64 / ε ^ 2) * P0 ^ 2 ≤ (64 / ε ^ 2) * Y :=
            mul_le_mul_of_nonneg_left hP0_sq_le_Y (by positivity)
          linarith
        have hP0_le_sqrt : P0 ≤ Real.sqrt N := by
          dsimp [P0]
          have hle : N ^ (ε / 8) ≤ N ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          have hs : N ^ ((1 : ℝ) / 2) = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
          linarith
        have hL_div_sqrt : Real.log N / Real.sqrt N ≤ 8 / ε := by
          have h1 : Real.log N / Real.sqrt N ≤ ((8 / ε) * P0) / Real.sqrt N :=
            div_le_div_of_nonneg_right hLbd (Real.sqrt_nonneg N)
          have h2 : ((8 / ε) * P0) / Real.sqrt N = (8 / ε) * (P0 / Real.sqrt N) := by ring
          have h3 : P0 / Real.sqrt N ≤ 1 := (div_le_one hsqrtpos).mpr hP0_le_sqrt
          have h4 : (8 / ε) * (P0 / Real.sqrt N) ≤ (8 / ε) * 1 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          linarith
        have hL_le_epsY : Real.log N ≤ (8 / ε) * Y := by
          have hP0_le_Neps : P0 ≤ N ^ ε := by
            dsimp [P0]
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          have h1 : (8 / ε) * P0 ≤ (8 / ε) * Y :=
            mul_le_mul_of_nonneg_left (hP0_le_Neps.trans hYε) (by positivity)
          linarith
        have hterm1 : (Real.log N) ^ 2 / Real.log 2 * (2 * Y / Real.sqrt N) ≤
            (32 / Real.log 2) * Y := by
          have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h2 : (Real.log N) ^ 2 / Real.log 2 ≤
              (16 * Real.sqrt N) / Real.log 2 :=
            div_le_div_of_nonneg_right hL2_le_sqrt hlog2pos.le
          have hYpart : 0 ≤ 2 * Y / Real.sqrt N := by positivity
          have h3 : (16 * Real.sqrt N) / Real.log 2 * (2 * Y / Real.sqrt N) =
              (32 / Real.log 2) * Y := by
            have hs : Real.sqrt N ≠ 0 := hsqrtpos.ne'
            field_simp [hlog2pos.ne', hs]
            all_goals ring
          calc (Real.log N) ^ 2 / Real.log 2 * (2 * Y / Real.sqrt N)
              ≤ ((16 * Real.sqrt N) / Real.log 2) * (2 * Y / Real.sqrt N) :=
                  mul_le_mul_of_nonneg_right h2 hYpart
            _ = (32 / Real.log 2) * Y := h3
        have hterm2 : Real.log N * (2 * Y / Real.sqrt N) ≤ (16 / ε) * Y := by
          have h1 : Real.log N * (2 * Y / Real.sqrt N) =
              2 * Y * (Real.log N / Real.sqrt N) := by ring
          rw [h1]
          have h3 : 2 * Y * (Real.log N / Real.sqrt N) ≤ 2 * Y * (8 / ε) :=
            mul_le_mul_of_nonneg_left hL_div_sqrt (by positivity)
          calc 2 * Y * (Real.log N / Real.sqrt N) ≤ 2 * Y * (8 / ε) := h3
            _ = (16 / ε) * Y := by ring
        have hterm3 : (Real.log N) ^ 2 / Real.log 2 ≤
            (64 / (ε ^ 2 * Real.log 2)) * Y := by
          have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 : (Real.log N) ^ 2 / Real.log 2 ≤
              ((64 / ε ^ 2) * Y) / Real.log 2 :=
            div_le_div_of_nonneg_right hL2_le_epsY hlog2pos.le
          have h2 : ((64 / ε ^ 2) * Y) / Real.log 2 =
              (64 / (ε ^ 2 * Real.log 2)) * Y := by
            field_simp [hε.ne', hlog2pos.ne']; all_goals ring
          linarith
        have hnonprime_bound : Real.log N * (T.card : ℝ) ≤
            (32 / Real.log 2 + 16 / ε + 64 / (ε ^ 2 * Real.log 2) + 8 / ε) * Y := by
          have hKplus : (K : ℝ) + 1 ≤ Real.log N / Real.log 2 + 1 := by linarith
          have hRnonneg : 0 ≤ 2 * Y / Real.sqrt N + 1 := by positivity
          have hlhs_le : Real.log N * (T.card : ℝ) ≤
              Real.log N * ((Real.log N / Real.log 2 + 1) *
                (2 * Y / Real.sqrt N + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hN1)
            exact hTcard_lt.trans (mul_le_mul_of_nonneg_right hKplus hRnonneg)
          have hexpand : Real.log N * (Real.log N / Real.log 2 + 1) *
                (2 * Y / Real.sqrt N + 1) =
              (Real.log N) ^ 2 / Real.log 2 * (2 * Y / Real.sqrt N) +
                (Real.log N) ^ 2 / Real.log 2 +
                Real.log N * (2 * Y / Real.sqrt N) + Real.log N := by ring
          calc Real.log N * (T.card : ℝ)
              ≤ Real.log N * ((Real.log N / Real.log 2 + 1) *
                  (2 * Y / Real.sqrt N + 1)) := hlhs_le
            _ = Real.log N * (Real.log N / Real.log 2 + 1) *
                  (2 * Y / Real.sqrt N + 1) := by ring
            _ = (Real.log N) ^ 2 / Real.log 2 * (2 * Y / Real.sqrt N) +
                  (Real.log N) ^ 2 / Real.log 2 +
                  Real.log N * (2 * Y / Real.sqrt N) + Real.log N := hexpand
            _ ≤ (32 / Real.log 2) * Y + (64 / (ε ^ 2 * Real.log 2)) * Y +
                  (16 / ε) * Y + (8 / ε) * Y := by linarith
            _ = (32 / Real.log 2 + 16 / ε + 64 / (ε ^ 2 * Real.log 2) + 8 / ε) * Y := by
                  ring
        have hnonprime_le' : ∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime),
              ArithmeticFunction.vonMangoldt n ≤
            (32 / Real.log 2 + 16 / ε + 64 / (ε ^ 2 * Real.log 2) + 8 / ε) * Y :=
          hnonprime_le.trans hnonprime_bound
        have hS_le : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
            (4 / ε + 6000 / ε + 32 / Real.log 2 + 16 / ε +
              64 / (ε ^ 2 * Real.log 2) + 8 / ε) * Y := by
          calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
                (∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n) +
                (∑ n ∈ S.filter (fun n : ℕ => ¬ n.Prime),
                  ArithmeticFunction.vonMangoldt n) := hsplit_sum
            _ ≤ (4 / ε * Y + (6000 / ε) * Y) +
                (32 / Real.log 2 + 16 / ε + 64 / (ε ^ 2 * Real.log 2) + 8 / ε) * Y := by
                  linarith [hprime_final2, hnonprime_le']
            _ = (4 / ε + 6000 / ε + 32 / Real.log 2 + 16 / ε +
                  64 / (ε ^ 2 * Real.log 2) + 8 / ε) * Y := by ring
        have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hCge : 4 / ε + 6000 / ε + 32 / Real.log 2 + 16 / ε +
              64 / (ε ^ 2 * Real.log 2) + 8 / ε ≤ C := by
          dsimp [C]
          have hdiff :
              (1 + 2 * (Real.log 4 + 4) + 10000 / ε + 1000 / Real.log 2 +
                  1000 / (ε ^ 2 * Real.log 2)) -
                (4 / ε + 6000 / ε + 32 / Real.log 2 + 16 / ε +
                  64 / (ε ^ 2 * Real.log 2) + 8 / ε) =
              1 + 2 * (Real.log 4 + 4) + 3972 / ε + 968 / Real.log 2 +
                936 / (ε ^ 2 * Real.log 2) := by
            field_simp [hε.ne', hlog2pos.ne']; all_goals ring
          have hnn : 0 ≤ 1 + 2 * (Real.log 4 + 4) + 3972 / ε + 968 / Real.log 2 +
              936 / (ε ^ 2 * Real.log 2) := by positivity
          linarith
        calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
            ≤ (4 / ε + 6000 / ε + 32 / Real.log 2 + 16 / ε +
                64 / (ε ^ 2 * Real.log 2) + 8 / ε) * Y := hS_le
          _ ≤ C * Y := by
              dsimp [C]
              exact mul_le_mul_of_nonneg_right hCge hYnonneg
      · -- large Y case: containment in [0, N]
        push_neg at hYhalf
        have hsum_le_psi :
            ∑ n ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊, ArithmeticFunction.vonMangoldt n
              ≤ Chebyshev.psi N := by
          rw [Chebyshev.psi_eq_sum_Icc]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rw [Finset.mem_Ioc] at hn
            rw [Finset.mem_Icc]
            constructor
            · exact Nat.zero_le n
            · exact hn.2
          · intro n hn hns
            exact ArithmeticFunction.vonMangoldt_nonneg
        have hpsi := Chebyshev.psi_le_const_mul_self hNpos.le
        have hNle : N ≤ 2 * Y := by linarith
        have hCa : 2 * (Real.log 4 + 4) ≤ C := by
          dsimp [C]
          have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 : 0 ≤ 1 := by norm_num
          have h2 : 0 ≤ 10000 / ε := by positivity
          have h3 : 0 ≤ 1000 / Real.log 2 := by positivity
          have h4 : 0 ≤ 1000 / (ε ^ 2 * Real.log 2) := by positivity
          linarith
        have hcaseA : ∑ n ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊,
              ArithmeticFunction.vonMangoldt n ≤ C * Y := by
          calc ∑ n ∈ Finset.Ioc ⌊N - Y⌋₊ ⌊N⌋₊, ArithmeticFunction.vonMangoldt n
              ≤ (Real.log 4 + 4) * N := hsum_le_psi.trans hpsi
            _ ≤ (Real.log 4 + 4) * (2 * Y) := by
                  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
                  exact mul_le_mul_of_nonneg_left hNle (by linarith)
            _ = 2 * (Real.log 4 + 4) * Y := by ring
            _ ≤ C * Y := mul_le_mul_of_nonneg_right hCa hYnonneg
        exact hcaseA
    · -- ε > 1 is impossible for N ≥ 16 > 1
      push_neg at hεle
      have hlt : N < N ^ ε := by
        have h := Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < N) hεle
        rwa [Real.rpow_one] at h
      linarith

/-- Page 44 display 3: each squared Mangoldt weight is at most log N
 times its unsquared weight when its index is positive and at most N. -/
theorem mangoldt_square_le {N : ℝ} {n : ℕ} (hn : 1 ≤ n) (hnN : (n : ℝ) ≤ N) :
    (Λ n) ^ 2 ≤ Real.log N * Λ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Λ n ≤ Real.log N :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn0 hnN)
  nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

/-- Page 44 display 3: summing the pointwise square estimate for S1.
The short prime weight input is kept as an explicit premise. -/
theorem firstWeight_of_mangoldt {N Y C : ℝ} (hN : 1 ≤ N)
    (hsum : (∑ n ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, Λ n) ≤ C * Y) :
    firstWeight N Y ≤ C * Y * Real.log N := by
  have hpoint : ∀ n ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, (Λ n) ^ 2 ≤ Real.log N * Λ n := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    apply mangoldt_square_le (by omega)
    exact (show (n : ℝ) ≤ (⌊N⌋₊ : ℝ) by exact_mod_cast hhi).trans
      (Nat.floor_le (by linarith))
  calc firstWeight N Y ≤ ∑ n ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, Real.log N * Λ n :=
      Finset.sum_le_sum hpoint
    _ = Real.log N * ∑ n ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, Λ n := by rw [Finset.mul_sum]
    _ ≤ Real.log N * (C * Y) := mul_le_mul_of_nonneg_left hsum (Real.log_nonneg hN)
    _ = C * Y * Real.log N := by ring

/-- Page 44 display 3: the full S2 weight bound follows from Mathlib's
Chebyshev bound and does not require a short interval input. -/
theorem secondWeight_bound {N Y : ℝ} (hN : 1 ≤ N) (hY : 0 ≤ Y) (hYN : Y ≤ N) :
    secondWeight Y ≤ (Real.log 4 + 4) * Y * Real.log N := by
  have hpoint : ∀ n ∈ Icc 1 ⌊Y⌋₊, (Λ n) ^ 2 ≤ Real.log N * Λ n := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    apply mangoldt_square_le hlo
    exact ((show (n : ℝ) ≤ (⌊Y⌋₊ : ℝ) by exact_mod_cast hhi).trans (Nat.floor_le hY)).trans hYN
  have hsum : (∑ n ∈ Icc 1 ⌊Y⌋₊, Λ n) = Chebyshev.psi Y := by
    rw [Chebyshev.psi]
    congr 1
  calc secondWeight Y ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, Real.log N * Λ n := Finset.sum_le_sum hpoint
    _ = Real.log N * Chebyshev.psi Y := by rw [← Finset.mul_sum, hsum]
    _ ≤ Real.log N * ((Real.log 4 + 4) * Y) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hY) (Real.log_nonneg hN)
    _ = (Real.log 4 + 4) * Y * Real.log N := by ring

/-- LEAF. Page 44 display 3: the finite Fourier kernel comparison followed
by Cauchy Schwarz and Parseval, before any prime weight estimate.
This elementary operator leaf is independent of the cited density results. -/
theorem short_coefficient_operator :
    ∀ N Y H B K : ℝ, 16 ≤ H → 0 ≤ K →
      (∀ ξ : ℝ, kernelMass N Y H B ξ ≤ K) →
      (∑ m ∈ (Ioc ⌊N⌋₊ ⌊N + H⌋₊).filter Even,
        ‖minorCoefficient N Y H B m‖ ^ 2) ^ 2 ≤
        firstWeight N Y ^ 2 * secondWeight Y * K := by
  intro N Y H B K hH hK hk
  have hfinite := Decomp489g.finite_kernel_energy N Y H B K hH hK hk
  have hfirst := FiniteParseval489.first_minor_energy_le N Y H B
  have hsecond := FiniteParseval489.second_minor_energy_le N Y H B
  have hfirst0 : 0 ≤ ∫ x in minorDomain N Y H B, ‖firstSum N Y x‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hsecond0 : 0 ≤ ∫ x in minorDomain N Y H B, ‖secondSum Y x‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hweight :
      (∫ x in minorDomain N Y H B, ‖firstSum N Y x‖ ^ 2) ^ 2 *
        (∫ x in minorDomain N Y H B, ‖secondSum Y x‖ ^ 2) ≤
        firstWeight N Y ^ 2 * secondWeight Y :=
    mul_le_mul (pow_le_pow_left₀ hfirst0 hfirst 2) hsecond hsecond0 (sq_nonneg _)
  exact hfinite.trans (mul_le_mul_of_nonneg_right hweight hK)

#print axioms firstWeight
#print axioms secondWeight
#print axioms short_mangoldt_input
#print axioms mangoldt_square_le
#print axioms firstWeight_of_mangoldt
#print axioms secondWeight_bound
#print axioms short_coefficient_operator
end
end LeanLab.Languasco2004.Decomp489d
