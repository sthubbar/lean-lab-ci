/-
AI wrote the Lean code. CODEX task760.
Yamada, Explicit Chen's theorem, arXiv:1511.03409v2, pages 23 and 24.
-/
import LeanLab.ChenExplicit.Decomp1552bL72Small
import LeanLab.ChenExplicit.Decomp1552bRecut
import LeanLab.PNTPort.BV.Assembly
import LeanLab.Ternary78.CanonicalZeros104

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.D1552
open Decomp324

/-- For one conductor in Yamada eqs 100 and 101 on page 23, the prime sum
enters once for each primitive character. Only the prime deletion error
is multiplied by the number of characters. -/
theorem conductor_fiber_prime_bound {r d : ℕ} [NeZero r] [NeZero d] (hrd : r ∣ d)
    (A : Finset (DirichletCharacter ℂ r)) (c : ℕ → ℝ) (X Y Z : ℝ)
    (hX : 0 ≤ X) (hc : ∀ n, |c n| ≤ 1) :
    ∑ ψ ∈ A, ‖productCharSum (DirichletCharacter.changeLevel hrd ψ) c X Y Z‖ ≤
      X * ((∑ ψ ∈ A, ‖∑ p ∈ primesIco Z Y, ψ (p : ZMod r)‖) +
        (r.totient : ℝ) * d.primeFactors.card) := by
  classical
  let P := primesIco Z Y
  let S := fun (ψ : DirichletCharacter ℂ r) => ∑ p ∈ P, ψ (p : ZMod r)
  let T := fun (ψ : DirichletCharacter ℂ r) =>
    ∑ p ∈ P.filter (fun p => ¬ p ∣ d), ψ (p : ZMod r)
  have hprime (p) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2.1
  have hT (ψ : DirichletCharacter ℂ r) :
      ∑ p ∈ P, (DirichletCharacter.changeLevel hrd ψ) (p : ZMod d) = T ψ := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hpd : p ∣ d
    · rw [if_neg (not_not.mpr hpd)]
      exact MulChar.map_nonunit _ (fun hu =>
        (hprime p hp).coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p d).mp hu) hpd)
    · rw [if_pos hpd]
      have hcop := (hprime p hp).coprime_iff_not_dvd.mpr hpd
      simpa using ψ.changeLevel_eq_cast_of_dvd' hrd (Nat.isCoprime_iff_coprime.mpr hcop)
  have hn (χ : DirichletCharacter ℂ d) :
      ‖∑ n ∈ Ico 1 ⌈X⌉₊, (c n : ℂ) * χ (n : ZMod d)‖ ≤ X := by
    calc
      _ ≤ ∑ n ∈ Ico 1 ⌈X⌉₊, (1 : ℝ) := by
        apply norm_sum_le_of_le
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_one₀ (hc n) (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      _ = ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by simp
      _ ≤ X := by
        rcases Nat.eq_zero_or_pos ⌈X⌉₊ with h | h
        · simpa [h] using hX
        · rw [Nat.cast_sub h]
          push_cast
          linarith [Nat.ceil_lt_add_one hX]
  have herr := prime_sum_remove_divisors_sum A d (NeZero.ne d) P hprime
  calc
    _ ≤ ∑ ψ ∈ A, X * ‖T ψ‖ := by
      apply sum_le_sum
      intro ψ _
      rw [productCharSum_factor, norm_mul, ← hT]
      exact mul_le_mul_of_nonneg_right (hn _) (norm_nonneg _)
    _ = X * ∑ ψ ∈ A, ‖T ψ‖ := (mul_sum ..).symm
    _ ≤ X * ((∑ ψ ∈ A, ‖S ψ‖) + (r.totient : ℝ) * d.primeFactors.card) := by
      apply mul_le_mul_of_nonneg_left _ hX
      calc
        _ ≤ ∑ ψ ∈ A, (‖S ψ‖ + ‖T ψ - S ψ‖) :=
          sum_le_sum fun ψ _ => norm_le_norm_add_norm_sub' _ _
        _ = _ + ∑ ψ ∈ A, ‖T ψ - S ψ‖ := sum_add_distrib
        _ ≤ _ := add_le_add le_rfl herr

/-- Yamada page 24 after eq 104. Any subfamily of positive moduli below D
that are multiples of r has reciprocal totient mass at most
twice one plus log D divided by phi of r. -/
theorem conductor_multiples_totient_bound (D : ℝ) (hD : 1 ≤ D) (r : ℕ) (hr : 1 ≤ r)
    (S : Finset ℕ) (hS : ∀ d ∈ S, 0 < d ∧ (d : ℝ) < D) :
    ∑ d ∈ S.filter (r ∣ ·), (1 / (d.totient : ℝ)) ≤ 2 * (log D + 1) / r.totient := by
  have hf := (Nat.one_le_floor_iff D).2 hD
  have hlog : log (⌊D⌋₊ : ℝ) ≤ log D :=
    log_le_log (by exact_mod_cast hf) (Nat.floor_le (by linarith))
  have htotal := D1552.sum_inv_totient_le_two_log _ hf
  have hsub : S.filter (r ∣ ·) ⊆ (Icc 1 ⌊D⌋₊).filter (r ∣ ·) := by
    intro d hd
    obtain ⟨hds, hrd⟩ := mem_filter.mp hd
    obtain ⟨hd₁, hdD⟩ := hS d hds
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₁, Nat.le_floor hdD.le⟩, hrd⟩
  calc
    _ ≤ ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (r ∣ ·), (1 / (d.totient : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1 / (r.totient : ℝ)) * ∑ d ∈ Icc 1 ⌊D⌋₊, (1 / (d.totient : ℝ)) :=
      LeanLab.PNTPort.BV.sum_dvd_inv_totient_le hr _
    _ ≤ (1 / (r.totient : ℝ)) * (2 * (log D + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- For arbitrarily large even N the endpoint discrepancy occurs in the
full parameter range of Yamada page 23 eq 99, at conductor three and
cofactor one. All admissible choices of q one allow this conductor. -/
theorem eq101_endpoint_witness (T : ℝ) :
    ∃ (N p : ℕ), let Y := sqrt (N : ℝ)
      let A := (univ : Finset (DirichletCharacter ℂ 3)).filter (fun χ => χ.IsPrimitive)
      N = p ^ 2 + 1 ∧ Even N ∧ max T (exp (exp 36)) < N ∧ p.Prime ∧
      z8 N < (p : ℝ) ∧ (p : ℝ) < Y ∧
      log Y ^ 10 < Y ∧ Y ≤ N / z8 N ∧ Y * Y < 2 * N ∧
      3 < log Y ^ 10 ∧ 3 < sqrt (Y * Y) / log Y ^ 10 ∧
      (∀ q, Adm N q → ¬ q ∣ 3) ∧
      (∑ χ ∈ A, ‖(∑ v ∈ Nat.primesLE ⌊Y⌋₊, χ (v : ZMod 3)) -
        ∑ v ∈ Nat.primesLE p, χ (v : ZMod 3)‖) + (1 : ℕ).primeFactors.card <
        ∑ χ ∈ A, ‖∑ v ∈ primesIco p Y, χ (v : ZMod 3)‖ := by
  classical
  obtain ⟨p, hpbig, hp⟩ := Nat.exists_infinite_primes (⌈max T (exp (exp 36))⌉₊ + 5)
  have hp3 : 3 < p := by omega
  let N := p ^ 2 + 1
  let Y := sqrt (N : ℝ)
  have hpR : (3 : ℝ) < p := by exact_mod_cast hp3
  have hNid : (N : ℝ) = (p : ℝ) ^ 2 + 1 := by simp [N]
  have hN : max T (exp (exp 36)) < N := by
    have hpc : (⌈max T (exp (exp 36))⌉₊ : ℝ) < p := by exact_mod_cast (show ⌈max T (exp (exp 36))⌉₊ < p by omega)
    linarith [Nat.le_ceil (max T (exp (exp 36))), show (p : ℝ) < N by rw [hNid]; nlinarith]
  have hn := (le_max_right T _).trans_lt hN
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hn
  have hpY : (p : ℝ) < Y := by
    apply (Real.lt_sqrt (Nat.cast_nonneg _)).2
    linarith
  have hYp : Y < (p : ℝ) + 1 := by
    apply (Real.sqrt_lt hNp.le (by positivity)).2
    nlinarith
  have hz : z8 N < (p : ℝ) := by
    have hn1 : 1 < (N : ℝ) := by rw [hNid]; nlinarith
    have hz4 : z8 N ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
    refine hz4.trans_lt ?_
    have hp0 : 0 ≤ (p : ℝ) := by positivity
    rw [one_div, rpow_inv_lt_iff_of_pos hNp.le hp0 (by norm_num : (0 : ℝ) < 4)]
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, rpow_natCast, hNid]
    nlinarith [sq_nonneg ((p : ℝ) ^ 2 - 2), sq_nonneg ((p : ℝ) - 2)]
  obtain ⟨hX, hXu, hXY, -, -⟩ := Decomp324.size_window N hn
  have hlN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hn
  have hlf : 3 * (Nat.factorial 11 : ℝ) < log Y := by
    have hh := pow_div_factorial_le_exp 36 (by norm_num : (0 : ℝ) ≤ 36) 11
    norm_num at hh
    dsimp [Y]; rw [log_sqrt hNp.le]; norm_num; linarith
  have hl1 : 3 < log Y := by norm_num at hlf; linarith
  have hY0 : 0 < Y := sqrt_pos_of_pos hNp
  have hD : 3 < sqrt (Y * Y) / log Y ^ 10 := by
    rw [sqrt_mul_self hY0.le]
    apply (lt_div_iff₀ (pow_pos (by linarith) 10)).2
    have hh := pow_div_factorial_le_exp (log Y) (by linarith) 11
    rw [exp_log hY0] at hh
    refine lt_of_lt_of_le ?_ hh
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 11)).2
    nlinarith only [mul_lt_mul_of_pos_left hlf (pow_pos (by linarith : 0 < log Y) 10)]
  have hq (q : ℕ) (hq : Adm N q) : ¬ q ∣ 3 := by
    rcases hq with rfl | ⟨_, hq⟩
    · decide
    · have h59 : (59 : ℝ) ≤ q := (le_max_left _ _).trans hq
      have hq59 : 59 ≤ q := by exact_mod_cast h59
      exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have heven : Even N := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨2*a^2 + 2*a + 1, by dsimp [N]; rw [ha]; ring⟩
  have hcop : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hp3) (Nat.le_of_dvd (by decide : 0 < 3) h))
  obtain ⟨χ, -, hχ⟩ := LeanLab.Ternary78.Bennett.primitive_mod_three_exists
  refine ⟨N, p, rfl, heven, hN, hp, hz, hpY, hX, hXu, hXY, ?_, hD, hq, ?_⟩
  · have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hl1.le 10
    norm_num at hh; linarith
  · simpa only [show (1 : ℕ).primeFactors.card = 0 by simp, Nat.cast_zero, add_zero] using eq101_prime_left_endpoint hp hcop Y hpY hYp
      ((univ : Finset (DirichletCharacter ℂ 3)).filter (fun χ => χ.IsPrimitive))
      ⟨χ, mem_filter.mpr ⟨mem_univ _, hχ⟩⟩

/-- Yamada page 23, eq 100, with the conductor split at a real cutoff. -/
def conductorSectorAt (cut : ℝ) (small : Bool) (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) : ℝ :=
  ∑ d ∈ (range ⌈√(X * Y) / log Y ^ 10⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d),
    if hd : d = 0 then 0 else
      letI : NeZero d := ⟨hd⟩
      (1 / (d.totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
          if (decide ((χ.conductor : ℝ) < cut) == small) then
            ‖productCharSum χ c X Y Z‖ else 0

/-- Yamada page 23, eq 100. Orthogonality allows any conductor cutoff. -/
theorem discrepancy_le_sectors_at (cut : ℝ) (q₁ : ℕ) (c : ℕ → ℝ) (res : ℕ → ℕ)
    (X Y Z : ℝ) (hres : ∀ d, 0 < d → Nat.Coprime (res d) d) :
    (∑ d ∈ (range ⌈√(X * Y) / log Y ^ 10⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d),
      |∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
          (if (n * p : ℕ) ≡ res d [MOD d] then c n else 0) -
        (1 / (d.totient : ℝ)) * ∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
          (if Nat.Coprime (n * p) d then c n else 0)|) ≤
      conductorSectorAt cut true q₁ c X Y Z + conductorSectorAt cut false q₁ c X Y Z := by
  unfold conductorSectorAt
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hdpos := (mem_filter.mp hd).2.1
  have hd0 : d ≠ 0 := Nat.ne_of_gt hdpos
  haveI : NeZero d := ⟨hd0⟩
  simp only [dite_eq_right hd0]
  rw [← mul_add, ← sum_add_distrib]
  have hsplit (χ : DirichletCharacter ℂ d) :
      (if (decide ((χ.conductor : ℝ) < cut) == true) then
        ‖productCharSum χ c X Y Z‖ else 0) +
      (if (decide ((χ.conductor : ℝ) < cut) == false) then
        ‖productCharSum χ c X Y Z‖ else 0) = ‖productCharSum χ c X Y Z‖ := by
    by_cases h : (χ.conductor : ℝ) < cut <;> simp [h]
  simp_rw [hsplit]
  have hb := weighted_residue_error_le ((Ico 1 ⌈X⌉₊).product (primesIco Z Y))
    (fun t : ℕ × ℕ => t.1 * t.2) (fun t => c t.1) d (res d) (hres d hdpos)
  simpa only [Finset.product_eq_sprod, sum_product, productCharSum] using hb

/-- The elementary small conductor sum in Yamada page 23, eq 102, at a free cutoff. -/
theorem small_sector_aggregate_at (cut : ℝ) (hcut : 0 ≤ cut) (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ)
    (hc : ∀ n, |c n| ≤ 1) (hX : 0 ≤ X)
    (hD : 1 ≤ √(X * Y) / log Y ^ 10)
    (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hprime : ∀ (r : ℕ) [NeZero r], 2 ≤ r → (r : ℝ) < cut → ¬ q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ primesIco Z Y, ψ (p : ZMod r)‖ ≤ B r) :
    let L := cut
    let D := √(X * Y) / log Y^10
    conductorSectorAt cut true q₁ c X Y Z ≤ 2 * X * (log D + 1) *
      ((∑ r ∈ Ico 1 ⌈L⌉₊, B r / r.totient) + L * (log D / log 2)) := by
  classical
  let L := cut
  let D := √(X * Y) / log Y^10
  let W := log D / log 2
  let R := Ico 1 ⌈L⌉₊
  let S := (range ⌈D⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d)
  let f (r : ℕ) := X * (B r + r.totient * W)
  have hL0 : 0 ≤ L := hcut
  have hDlog : 0 ≤ log D := log_nonneg hD
  have hW : 0 ≤ W := div_nonneg hDlog (log_pos (by norm_num)).le
  have hf (r) : 0 ≤ f r := mul_nonneg hX (add_nonneg (hB r) (mul_nonneg (Nat.cast_nonneg _) hW))
  have hS (d) (hd : d ∈ S) : 0 < d ∧ (d : ℝ) < D :=
    ⟨(mem_filter.mp hd).2.1, Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1)⟩
  have hlocal (d : ℕ) (hd : d ∈ S) [NeZero d] :
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
        if (decide ((χ.conductor : ℝ) < L) == true) then ‖productCharSum χ c X Y Z‖ else 0) ≤
      ∑ r ∈ R, if r ∣ d then f r else 0 := by
    have hω : (d.primeFactors.card : ℝ) ≤ W := (Small1552b.omega_le_log d (NeZero.ne d)).trans
      (div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast (hS d hd).1)
        (hS d hd).2.le) (log_pos (by norm_num)).le)
    rw [nonprincipal_sum_by_conductor]
    calc
      _ ≤ ∑ r ∈ d.divisors.filter (fun r => r ≠ 1), if (r : ℝ) < L then f r else 0 := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hrd, hr1⟩ := mem_filter.mp hr
        have hrdvd := (Nat.mem_divisors.mp hrd).1
        have hrpos := Nat.pos_of_mem_divisors hrd
        haveI : NeZero r := ⟨hrpos.ne'⟩
        rw [dif_pos hrdvd]
        let A := (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)
        have he (ψ : DirichletCharacter ℂ r) (hψ : ψ ∈ A) :
            (DirichletCharacter.changeLevel hrdvd ψ).conductor = r :=
          (DirichletCharacter.conductor_changeLevel ψ hrdvd).trans
            ((DirichletCharacter.isPrimitive_def ψ).mp (mem_filter.mp hψ).2)
        by_cases hrL : (r : ℝ) < L
        · rw [if_pos hrL]
          calc
            _ = ∑ ψ ∈ A, ‖productCharSum (DirichletCharacter.changeLevel hrdvd ψ) c X Y Z‖ := by
              apply sum_congr rfl
              intro ψ hψ
              simp [he ψ hψ, hrL]
            _ ≤ _ := (conductor_fiber_prime_bound hrdvd A c X Y Z hX hc).trans
              (mul_le_mul_of_nonneg_left (add_le_add
                (hprime r (by omega) hrL (fun h => (mem_filter.mp hd).2.2 (h.trans hrdvd)))
                (mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _))) hX)
        · rw [if_neg hrL]
          apply le_of_eq
          apply sum_eq_zero
          intro ψ hψ
          simp [he ψ hψ, hrL]
      _ = ∑ r ∈ (d.divisors.filter (fun r => r ≠ 1)).filter (fun r : ℕ => (r : ℝ) < L), f r :=
        (sum_filter ..).symm
      _ ≤ ∑ r ∈ R.filter (· ∣ d), f r := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hf r)
        intro r hr
        obtain ⟨hr', hrL⟩ := mem_filter.mp hr
        have hdr := (mem_filter.mp hr').1
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hdr, Nat.lt_ceil.mpr hrL⟩,
          (Nat.mem_divisors.mp hdr).1⟩
      _ = _ := sum_filter ..
  have hcard : (R.card : ℝ) ≤ L := by
    change ((Ico 1 ⌈L⌉₊).card : ℝ) ≤ L
    rw [Nat.card_Ico]
    rcases Nat.eq_zero_or_pos ⌈L⌉₊ with h | h
    · simpa [h] using hL0
    · rw [Nat.cast_sub h]; push_cast
      linarith [Nat.ceil_lt_add_one hL0]
  change conductorSectorAt cut true q₁ c X Y Z ≤ _
  unfold conductorSectorAt
  calc
    _ ≤ ∑ d ∈ S, (1 / (d.totient : ℝ)) * ∑ r ∈ R, if r ∣ d then f r else 0 := by
      apply sum_le_sum
      intro d hd
      have hd0 := (hS d hd).1.ne'
      haveI : NeZero d := ⟨hd0⟩
      rw [dif_neg hd0]
      exact mul_le_mul_of_nonneg_left (hlocal d hd) (by positivity)
    _ = ∑ r ∈ R, f r * ∑ d ∈ S.filter (r ∣ ·), (1 / (d.totient : ℝ)) := by
      simp only [mul_sum, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ ≤ ∑ r ∈ R, f r * (2 * (log D + 1) / r.totient) := by
      exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
        (conductor_multiples_totient_bound D hD r (mem_Ico.mp hr).1 S hS) (hf r)
    _ = 2 * X * (log D + 1) * ((∑ r ∈ R, B r / r.totient) + R.card * W) := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro r hr
      have hφ : (r.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (mem_Ico.mp hr).1).ne'
      dsimp only [f]
      field_simp
      <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hW)

/-- Yamada page 23 eqs 101 and 102. Regroup the small sector while keeping
one aggregate prime character bound B(r) per conductor. Its contribution
is weighted by the reciprocal totient of the conductor. -/
theorem small_sector_aggregate (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ)
    (hc : ∀ n, |c n| ≤ 1) (hX : 0 ≤ X)
    (hD : 1 ≤ √(X * Y) / log Y ^ 10)
    (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hprime : ∀ (r : ℕ) [NeZero r], 2 ≤ r → (r : ℝ) < log Y ^ 10 → ¬ q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ primesIco Z Y, ψ (p : ZMod r)‖ ≤ B r) :
    let L := log Y ^ 10
    let D := √(X * Y) / L
    sectorMass true q₁ c X Y Z ≤ 2 * X * (log D + 1) *
      ((∑ r ∈ Ico 1 ⌈L⌉₊, B r / r.totient) + L * (log D / log 2)) := by
  exact small_sector_aggregate_at (log Y^10) (by positivity) q₁ c X Y Z hc hX hD B hB hprime

/-- The allocation in Yamada page 23, eq 102, for a cutoff below the tenth log power. -/
theorem small_sector_budget_at (cut : ℝ) (hcut : 0 ≤ cut) (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hX : log Y ^ 10 < X) (hXY : X * Y < 2 * N) (hY : z8 N < Y)
    (hcutL : cut ≤ log Y ^ 10)
    (hprime : ∀ (r : ℕ) [NeZero r], 2 ≤ r → (r : ℝ) < cut → ¬ q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ primesIco Z Y, ψ (p : ZMod r)‖ ≤ Y / (1000 * log Y ^ 10)) :
    conductorSectorAt cut true q₁ c X Y Z ≤ exp (-146) * X * Y / log Y ^ 4 := by
  classical
  let t := log Y
  let L := t ^ 10
  let D := √(X * Y) / L
  let ℓ := log D
  let W := ℓ / log 2
  let b := Y / (1000 * t ^ 10)
  let E := exp (-146) * X * Y / t ^ 4
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hlogN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hYp : 0 < Y := (rpow_pos_of_pos hNp _).trans hY
  have hlogNY : log N / 8 < t := by
    have hz := log_lt_log (rpow_pos_of_pos hNp _) hY
    rw [log_rpow hNp] at hz
    dsimp [t]; linarith
  have ht : exp 33 ≤ t := by
    have he : (8 : ℝ) < exp 3 := by
      have hh := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0 : ℝ) ≤ 2)
        (by decide : 3 ≠ 0)
      rw [← exp_nat_mul] at hh
      norm_num at hh
      exact hh
    have h := mul_lt_mul_of_pos_left he (exp_pos (33 : ℝ))
    rw [← exp_add] at h
    norm_num at h
    linarith
  have ht1 : 1 ≤ t := (one_le_exp_iff.mpr (by norm_num)).trans ht
  have ht0 : 0 < t := by linarith
  have hL1 : 1 ≤ L := one_le_pow₀ ht1
  have hXp : 0 < X := (pow_pos ht0 10).trans hX
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨hD, _, hbudget⟩ := Small1552b.sector_arith N hN X Y hX hXY hY
  have hℓ : 0 ≤ ℓ := log_nonneg hD
  have hℓt : ℓ ≤ 5 * t := by
    have hdiv : D ≤ sqrt (X * Y) := div_le_self (sqrt_nonneg _) hL1
    have hh := log_le_log (lt_of_lt_of_le zero_lt_one hD) hdiv
    rw [log_sqrt (mul_nonneg hXp.le hYp.le)] at hh
    have hh' := log_le_log (mul_pos hXp hYp) hXY.le
    rw [log_mul (by norm_num) hNp.ne'] at hh'
    dsimp [ℓ]; linarith [Real.log_two_lt_d9]
  have hrecip : (∑ r ∈ Ico 1 ⌈L⌉₊, b / r.totient) ≤ b * (2 * (log L + 1)) := by
    have hh := mul_le_mul_of_nonneg_left (recip_totient_real_cutoff L hL1) hb
    simpa only [mul_sum, mul_one_div] using hh
  have hprimepart : 2 * X * (ℓ + 1) * (b * (2 * (log L + 1))) ≤ E / 3 := by
    have hh := mul_le_mul_of_nonneg_right (eq102_aggregate_budget t ℓ ht hℓ hℓt)
      (mul_nonneg hXp.le hYp.le)
    dsimp only [b, E, L]
    convert hh using 1 <;> field_simp [ht0.ne'] <;> ring
  have hdel : 3 * X * W * L * (ℓ + 1) ≤ E := by
    refine le_trans ?_ hbudget
    have hW' : W ≤ exp (-147) * Y / t ^ 16 + W :=
      le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW' (by positivity)) (by positivity : 0 ≤ L))
      (by linarith : 0 ≤ ℓ + 1)
  have hfactor : 0 ≤ 2 * X * (ℓ + 1) := mul_nonneg (by positivity) (by linarith)
  calc
    _ ≤ 2 * X * (ℓ + 1) * ((∑ r ∈ Ico 1 ⌈L⌉₊, b / r.totient) + L * W) :=
      (small_sector_aggregate_at cut hcut q₁ c X Y Z hc hXp.le hD (fun _ => b) (fun _ => hb) hprime).trans
        (mul_le_mul_of_nonneg_left (add_le_add
          (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.ceil_mono hcutL))
            (fun _ _ _ => by positivity))
          (mul_le_mul_of_nonneg_right hcutL (div_nonneg hℓ (log_pos (by norm_num)).le))) hfactor)
    _ ≤ 2 * X * (ℓ + 1) * (b * (2 * (log L + 1)) + L * W) :=
      mul_le_mul_of_nonneg_left (add_le_add hrecip le_rfl) hfactor
    _ ≤ E := by nlinarith only [hprimepart, hdel]

/-- Small conductor budget using an aggregate interval bound, as in
Yamada page 23 eqs 101 and 102. The interval estimate is the analytic input. -/
theorem small_sector_of_interval_aggregate (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hX : log Y ^ 10 < X) (hXY : X * Y < 2 * N) (hY : z8 N < Y)
    (hprime : ∀ (r : ℕ) [NeZero r], 2 ≤ r → (r : ℝ) < log Y ^ 10 → ¬ q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ primesIco Z Y, ψ (p : ZMod r)‖ ≤ Y / (1000 * log Y ^ 10)) :
    sectorMass true q₁ c X Y Z ≤ exp (-146) * X * Y / log Y ^ 4 := by
  exact small_sector_budget_at (log Y^10) (by positivity) N q₁ hN c X Y Z hc hX hXY hY le_rfl hprime

/-- The S88 small sector implication follows without any reciprocal
totient input. Its analytic hypothesis is the individual prime sum
estimate in Decomp1552bSplitL72. -/
theorem small_sector_of_individual_prime_bound (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hX : log Y ^ 10 < X) (hXY : X * Y < 2 * N) (hY : z8 N < Y)
    (hprime : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ≠ 1 →
      (r : ℝ) < log Y ^ 10 → ¬ q₁ ∣ r →
      ‖∑ p ∈ primesIco Z Y, χ (p : ZMod r)‖ ≤ exp (-147) * Y / log Y ^ 16) :
    sectorMass true q₁ c X Y Z ≤ exp (-146) * X * Y / log Y ^ 4 := by
  classical
  let L := log Y ^ 10
  let D := sqrt (X * Y) / L
  let b := exp (-147) * Y / log Y ^ 16
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hXp : 0 ≤ X := hL.trans hX.le
  have hYp : 0 ≤ Y := (rpow_nonneg (Nat.cast_nonneg _) _).trans hY.le
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨hD, _, hfinal⟩ := Small1552b.sector_arith N hN X Y hX hXY hY
  have hℓ : 0 ≤ log D := log_nonneg hD
  have hW : 0 ≤ log D / log 2 := div_nonneg hℓ (log_pos (by norm_num)).le
  have hB (r : ℕ) [NeZero r] (hr : 2 ≤ r) (hrL : (r : ℝ) < L) (hq : ¬ q₁ ∣ r) :
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ primesIco Z Y, ψ (p : ZMod r)‖ ≤ r.totient * b := by
    let A := (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)
    have hcA : A.card ≤ r.totient := by
      rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r, Nat.card_eq_fintype_card]
      exact card_le_univ _
    calc
      _ ≤ ∑ _ψ ∈ A, b := sum_le_sum fun ψ hψ => hprime r ψ (mem_filter.mp hψ).2
        (LeanLab.PNTPort.BV.ne_one_of_isPrimitive hr (mem_filter.mp hψ).2) hrL hq
      _ = A.card * b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcA) hb
  have hsum : (∑ r ∈ Ico 1 ⌈L⌉₊, (r.totient : ℝ) * b / r.totient) ≤ L * b := by
    have he : ∀ r ∈ Ico 1 ⌈L⌉₊, (r.totient : ℝ) * b / r.totient = b := by
      intro r hr
      have hφ : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (mem_Ico.mp hr).1).ne'
      field_simp
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, Nat.card_Ico]
    apply mul_le_mul_of_nonneg_right _ hb
    rcases Nat.eq_zero_or_pos ⌈L⌉₊ with h | h
    · simpa [h] using hL
    · rw [Nat.cast_sub h]; push_cast
      linarith [Nat.ceil_lt_add_one hL]
  have hfac : 0 ≤ 2 * X * (log D + 1) := mul_nonneg (by positivity) (by linarith)
  calc
    _ ≤ 2 * X * (log D + 1) *
      ((∑ r ∈ Ico 1 ⌈L⌉₊, (r.totient : ℝ) * b / r.totient) + L * (log D / log 2)) :=
      small_sector_aggregate q₁ c X Y Z hc hXp hD (fun r => r.totient * b)
        (fun r => mul_nonneg (Nat.cast_nonneg _) hb) hB
    _ ≤ 2 * X * (log D + 1) * (L * b + L * (log D / log 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) hfac
    _ = 2 * (X * (b + log D / log 2) * L * (log D + 1)) := by ring
    _ ≤ 3 * (X * (b + log D / log 2) * L * (log D + 1)) := by gcongr <;> linarith
    _ = 3 * X * (b + log D / log 2) * L * (log D + 1) := by ring
    _ ≤ _ := hfinal

/-- A square root number of primes fits the full Yamada page 22 eq 99
budget throughout the Chen size range. No prime distribution input is used. -/
theorem lemma72_of_sqrt_prime_count (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (res : ℕ → ℕ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hres : ∀ d, 0 < d → (res d).Coprime d)
    (hX : log Y ^ 10 < X) (hXY : X * Y < 2 * N) (hY : z8 N < Y)
    (hP : ((primesIco Z Y).card : ℝ) ≤ sqrt Y) :
    Lemma72At q₁ c res X Y Z := by
  classical
  let t := log Y
  let D := √(X * Y) / t ^ 10
  let S := (range ⌈D⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d)
  let P := primesIco Z Y
  let I := Ico 1 ⌈X⌉₊
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hYp : 0 < Y := (rpow_pos_of_pos hNp _).trans hY
  have hlN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hl : log N / 8 < t := by
    have hh := log_lt_log (rpow_pos_of_pos hNp _) hY
    rw [log_rpow hNp] at hh
    dsimp [t]; linarith
  have ht : exp 33 ≤ t := by
    have he : (8 : ℝ) < exp 3 := by
      have hh := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0 : ℝ) ≤ 2)
        (by decide : 3 ≠ 0)
      rw [← exp_nat_mul] at hh
      norm_num at hh
      exact hh
    have hh := mul_lt_mul_of_pos_left he (exp_pos (33 : ℝ))
    rw [← exp_add] at hh
    norm_num at hh
    linarith
  have ht1 : 1 ≤ t := (one_le_exp_iff.mpr (by norm_num)).trans ht
  have ht0 : 0 < t := by linarith
  have hX1 : 1 ≤ X := (one_le_pow₀ ht1).trans hX.le
  have hXp : 0 < X := zero_lt_one.trans_le hX1
  have hD : 1 ≤ D := (Small1552b.sector_arith N hN X Y hX hXY hY).1
  have hlogD : log D ≤ 5*t := by
    have hd := div_le_self (sqrt_nonneg (X * Y)) (one_le_pow₀ ht1 (n := 10))
    have hh := log_le_log (zero_lt_one.trans_le hD) hd
    rw [log_sqrt (mul_nonneg hXp.le hYp.le)] at hh
    have hh' := log_le_log (mul_pos hXp hYp) hXY.le
    rw [log_mul (by norm_num) hNp.ne'] at hh'
    linarith [Real.log_two_lt_d9]
  have hSc : (S.card : ℝ) ≤ D := by
    have hsub : S ⊆ Ico 1 ⌈D⌉₊ := fun d hd =>
      mem_Ico.mpr ⟨(mem_filter.mp hd).2.1, mem_range.mp (mem_filter.mp hd).1⟩
    refine (by exact_mod_cast card_le_card hsub : (S.card : ℝ) ≤ (Ico 1 ⌈D⌉₊).card).trans ?_
    have hcpos : 1 ≤ ⌈D⌉₊ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hD)
    rw [Nat.card_Ico, Nat.cast_sub hcpos]
    push_cast
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hD)]
  have hrec : ∑ d ∈ S, (1 / (d.totient : ℝ)) ≤ 2 * (log D + 1) := by
    refine le_trans ?_ (recip_totient_real_cutoff D hD)
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun d hd => mem_Ico.mpr ⟨(mem_filter.mp hd).2.1, mem_range.mp (mem_filter.mp hd).1⟩
    · intros; positivity
  have hsum : (∑ d ∈ S, (2 * X / d.totient + 2)) ≤ 4*X*(log D+1)+2*D := by
    simp_rw [show ∀ d : ℕ, 2 * X / d.totient = 2 * X * (1 / d.totient) by intro; ring]
    rw [sum_add_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hrec (by positivity : 0 ≤ 2*X)]
  have hper (d : ℕ) (hd : d ∈ S) :
      |(∑ n ∈ I, ∑ p ∈ P, if n * p ≡ res d [MOD d] then c n else 0) -
        (1 / (d.totient : ℝ)) * ∑ n ∈ I, ∑ p ∈ P,
          if Nat.Coprime (n * p) d then c n else 0| ≤ P.card * (2*X/d.totient + 2) := by
    rw [sum_comm (s := I) (t := P), sum_comm (s := I) (t := P), mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hd0 := (mem_filter.mp hd).2.1
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := P) fun p _ =>
      single_factor_residue_error d (res d) p hd0 (hres d hd0) c X hXp.le hc
  have hbig : (1000000000 : ℝ) ≤ t := by
    have hh := pow_div_factorial_le_exp 33 (by norm_num : (0 : ℝ) ≤ 33) 13
    norm_num at hh; linarith
  have hsY : exp 144 * (48 * t ^ 5) ≤ sqrt Y := by
    have hex := pow_div_factorial_le_exp (t/4) (by positivity) 6
    have hpoly : 48 * t ^ 5 ≤ exp (t/4) := by
      refine le_trans ?_ hex
      norm_num
      have hmin : (48 * 4096 * 720 : ℝ) ≤ t := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hmin (pow_nonneg ht0.le 5)]
    have he144 : exp 144 ≤ exp (t/4) := exp_le_exp.mpr (by linarith)
    have heq : exp (t/4) * exp (t/4) = sqrt Y := by
      rw [← exp_add, show t/4+t/4=t/2 by ring, ← log_sqrt hYp.le, exp_log (sqrt_pos_of_pos hYp)]
    exact (mul_le_mul he144 hpoly (by positivity) (exp_pos _).le).trans_eq heq
  have hcoef : 48*t^5 ≤ exp (-144) * sqrt Y := by
    have hh := mul_le_mul_of_nonneg_left hsY (exp_pos (-144 : ℝ)).le
    rwa [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hh
  have hfirst : sqrt Y * (4*X*(log D+1)) ≤ exp (-144) * X * Y / (2*t^4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ X * sqrt Y)
    have hlog : log D + 1 ≤ 6*t := by linarith
    have hfac := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 8 * sqrt Y * X * t^4)
    nlinarith only [hh, hfac, show X * exp (-144) * (sqrt Y)^2 = X * exp (-144)*Y by rw [sq_sqrt hYp.le]]
  have hsix : (4 : ℝ) ≤ exp (-144) * t^6 := by
    calc
      4 ≤ exp 54 := by linarith [add_one_le_exp (54 : ℝ)]
      _ = exp (-144) * exp 33 ^ 6 := by rw [← exp_nat_mul, ← exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ht 6) (exp_pos _).le
  have hsecond : sqrt Y * (2*D) ≤ exp (-144) * X * Y / (2*t^4) := by
    have hsx : sqrt X ≤ X := (sqrt_le_iff.mpr ⟨hXp.le, by nlinarith [mul_le_mul_of_nonneg_right hX1 hXp.le]⟩)
    dsimp only [D]
    rw [sqrt_mul hXp.le]
    field_simp
    have hh := mul_le_mul_of_nonneg_left hsix (by positivity : 0 ≤ X*Y)
    have hsq := sq_sqrt hYp.le
    nlinarith only [hh, mul_le_mul_of_nonneg_right hsx (by positivity : 0 ≤ 4*Y),
      show sqrt X * sqrt Y ^ 2 = sqrt X * Y by rw [hsq]]
  unfold Lemma72At
  calc
    _ ≤ ∑ d ∈ S, P.card * (2*X/d.totient + 2) := sum_le_sum hper
    _ = _ := (mul_sum ..).symm
    _ ≤ sqrt Y * (4*X*(log D+1)+2*D) :=
      mul_le_mul hP hsum (sum_nonneg fun _ _ => by positivity) (sqrt_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      refine (add_le_add hfirst hsecond).trans_eq ?_
      dsimp only [t]; ring

end LeanLab.ChenExplicit.D1552
