/-
AI wrote the Lean code. CODEX task760.
T. Yamada, Explicit Chen's theorem, arXiv:1511.03409v2.
-/
import LeanLab.ChenExplicit.Decomp1552b
import LeanLab.ChenExplicit.BJSThm51

open Finset Real
open scoped Classical

namespace LeanLab.ChenExplicit.D1552

/-- Yamada page 23 before eq 101. The tenth power logarithmic saving
implies the displayed fourth power saving throughout the Chen range. -/
theorem eq101_tenth_power_saving (N : ℕ) (hN : exp (exp 36) < N)
    (x : ℝ) (hx : z8 N ≤ x) :
    (1 / 10000 : ℝ) * x / log x ^ 10 < exp (-212) * x / log x ^ 4 := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hz : 0 < z8 N := rpow_pos_of_pos hNp _
  have hxp := hz.trans_le hx
  have hlogN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hlogz : log (z8 N) = (1 / 8 : ℝ) * log N := log_rpow hNp _
  have hL : exp 36 / 8 ≤ log x := by linarith [log_le_log hz hx]
  have hLp : 0 < log x := (by positivity : 0 < exp 36 / 8).trans_le hL
  have he : (5 / 2 : ℝ) ≤ exp 1 := by
    have hh := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at hh
    linarith
  have h4 : (5 / 2 : ℝ) ^ 4 ≤ exp 4 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) he 4 using 1
    rw [← exp_nat_mul]
    norm_num
  have hscalar : (1 / 10000 : ℝ) < exp (-212) * log x ^ 6 := by
    calc
      _ < exp 4 / 8 ^ 6 := by norm_num at h4 ⊢; linarith
      _ = exp (-212) * (exp 36 / 8) ^ 6 := by
        rw [div_pow, ← exp_nat_mul, ← mul_div_assoc, ← exp_add]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hL 6) (exp_nonneg _)
  apply (div_lt_div_iff₀ (pow_pos hLp 10) (pow_pos hLp 4)).2
  convert mul_lt_mul_of_pos_right hscalar (mul_pos hxp (pow_pos hLp 4)) using 1 <;> ring

/-- On powers of two with no excluded prime, the error coefficient in eq 117
on page 27 is strictly smaller than the coefficient in eq 40 on page 10. -/
theorem eq117_correction_lt_eq40 (k : ℕ) (hN : exp (exp 36) < ((2 ^ k : ℕ) : ℝ)) :
    let N := 2 ^ k
    let L := log (Dsv N)
    let s := L / log (y3 N)
    let E := F1lin s / L + 29887013 / 100000 / (L * √L)
    U1 N 0 * E < 2 * E := by
  let N : ℕ := 2 ^ k
  change exp (exp 36) < (N : ℝ) at hN
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hlogN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hlogN₁ : 1 < log N := (one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 36)).trans hlogN
  have hy : log (y3 N) = (1 / 3 : ℝ) * log N := log_rpow hNp _
  obtain ⟨hypos, hDpos, -⟩ := logs_pos N 0 hN
  have hD : log (Dsv N) ≤ log N / 2 := by
    unfold Dsv
    rw [log_div (sqrt_pos_of_pos hNp).ne' (pow_pos (by linarith : 0 < log N) _).ne',
      log_sqrt hNp.le, log_pow]
    linarith [log_nonneg hlogN₁.le]
  have hs : log (Dsv N) / log (y3 N) ≤ 3 / 2 :=
    (div_le_iff₀ hypos).2 (by rw [hy]; linarith)
  have hγ : 0 < eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have hF : 0 < F1lin (log (Dsv N) / log (y3 N)) := by
    unfold F1lin
    linarith [one_lt_exp_iff.mpr hγ]
  have hU : U1 N 0 < 2 := by
    simp only [U1, Nat.not_prime_zero, false_and, ite_false, mul_one, N, BJS51.U_two_pow]
    have ht : twinC ≤ 1 := by linarith [twinC_le_06614]
    have he : exp (-eulerMascheroniConstant) < 1 := exp_lt_one_iff.mpr (by linarith)
    calc
      _ ≤ 2 * exp (-eulerMascheroniConstant) * 1 :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ < 2 := by linarith
  apply mul_lt_mul_of_pos_right hU
  exact add_pos (div_pos hF hDpos) (by positivity)

/-- The conductor cutoff in Yamada page 23 eq 101 depends on the endpoint.
For any exclusion other than one, there is a permitted prime conductor
above the cutoff at Z and below the cutoff at Y when log Y is at least
twice log Z. -/
theorem prime_between_endpoint_cutoffs (q₁ : ℕ) (hq : q₁ ≠ 1) (Y Z : ℝ)
    (hZ : 1 ≤ log Z) (hYZ : 2 * log Z ≤ log Y) :
    ∃ r : ℕ, r.Prime ∧ ¬ q₁ ∣ r ∧ log Z ^ 10 < (r : ℝ) ∧ (r : ℝ) < log Y ^ 10 := by
  let m := ⌈log Z ^ 10⌉₊
  have hL : 1 ≤ log Z ^ 10 := one_le_pow₀ hZ
  have hm : log Z ^ 10 ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hm
    linarith
  have hm' : (m : ℝ) < log Z ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * log Z) hYZ 10
  rw [mul_pow] at hh
  norm_num at hh
  have htop : 4 * (m : ℝ) < log Y ^ 10 := by linarith
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
  obtain ⟨t, ht, hpt, ht2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hex : ∃ r : ℕ, r.Prime ∧ ¬ q₁ ∣ r ∧ m < r ∧ r ≤ 4 * m := by
    by_cases hd : q₁ ∣ p
    · have heq : q₁ = p := ((Nat.dvd_prime hp).mp hd).resolve_left hq
      have hnt : ¬ q₁ ∣ t := fun h =>
        (ne_of_lt hpt) (heq.symm.trans (((Nat.dvd_prime ht).mp h).resolve_left hq))
      exact ⟨t, ht, hnt, hmp.trans hpt, by omega⟩
    · exact ⟨p, hp, hd, hmp, by omega⟩
  obtain ⟨r, hr, hqr, hmr, hr4⟩ := hex
  exact ⟨r, hr, hqr, hm.trans_lt (by exact_mod_cast hmr),
    lt_of_le_of_lt (by exact_mod_cast hr4) htop⟩

/-- Yamada page 23 eq 101 at s equal to one. With closed prime counting
prefixes, their difference is zero when the interval starts at a prime
and ends before the next integer. The half-open prime sum retains that prime. -/
theorem eq101_prime_left_endpoint {r p : ℕ} [NeZero r] (hp : p.Prime) (hpr : p.Coprime r)
    (Y : ℝ) (hlo : (p : ℝ) < Y) (hhi : Y < (p : ℝ) + 1)
    (A : Finset (DirichletCharacter ℂ r)) (hA : A.Nonempty) :
    (∑ χ ∈ A, ‖(∑ q ∈ Nat.primesLE ⌊Y⌋₊, χ (q : ZMod r)) -
      ∑ q ∈ Nat.primesLE p, χ (q : ZMod r)‖) <
    ∑ χ ∈ A, ‖∑ q ∈ primesIco p Y, χ (q : ZMod r)‖ := by
  have hfloor : ⌊Y⌋₊ = p := (Nat.floor_eq_iff ((Nat.cast_nonneg p).trans hlo.le)).mpr ⟨hlo.le, hhi⟩
  have hset : primesIco p Y = {p} := by
    ext q
    simp only [primesIco, mem_filter, mem_range, Nat.lt_ceil, mem_singleton]
    constructor
    · rintro ⟨hqY, -, hpq⟩
      have hqp : q < p + 1 := by exact_mod_cast hqY.trans hhi
      exact le_antisymm (by omega) (by exact_mod_cast hpq)
    · rintro rfl
      exact ⟨hlo, hp, le_rfl⟩
  have hu := (ZMod.isUnit_iff_coprime p r).mpr hpr
  have hn (χ : DirichletCharacter ℂ r) : ‖χ (p : ZMod r)‖ = 1 := by
    simpa [hu.unit_spec] using χ.unit_norm_eq_one hu.unit
  simp only [hfloor, sub_self, norm_zero, sum_const_zero, hset, sum_singleton, hn,
    sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hA.card_pos

/-- With closed prime prefixes, two endpoint terms bound the discrepancy
introduced by the half-open interval in Yamada page 23 eq 101. -/
theorem eq101_closed_prefix_bound {r : ℕ} [NeZero r] (A : Finset (DirichletCharacter ℂ r))
    (Z Y : ℝ) (hZ : 0 ≤ Z) (hZY : Z ≤ Y) :
    ∑ χ ∈ A, ‖∑ p ∈ primesIco Z Y, χ (p : ZMod r)‖ ≤
      (∑ χ ∈ A, ‖(∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ (p : ZMod r)) -
        ∑ p ∈ Nat.primesLE ⌊Z⌋₊, χ (p : ZMod r)‖) + 2 * A.card := by
  let O := primesIco 0
  let C (x : ℝ) := Nat.primesLE ⌊x⌋₊
  have ho (p : ℕ) (x : ℝ) : p ∈ O x ↔ p.Prime ∧ (p : ℝ) < x := by
    simp [O, primesIco, Nat.lt_ceil, and_comm]
  have hc (p : ℕ) (x : ℝ) (hx : 0 ≤ x) : p ∈ C x ↔ (p : ℝ) ≤ x ∧ p.Prime := by
    simp [C, Nat.mem_primesLE, Nat.le_floor_iff hx]
  have hsub (x : ℝ) (hx : 0 ≤ x) : O x ⊆ C x := by
    intro p hp
    obtain ⟨hprime, hp⟩ := (ho p x).mp hp
    exact (hc p x hx).mpr ⟨hp.le, hprime⟩
  have hboundary (χ : DirichletCharacter ℂ r) (x : ℝ) (hx : 0 ≤ x) :
      ‖(∑ p ∈ C x, χ (p : ZMod r)) - ∑ p ∈ O x, χ (p : ZMod r)‖ ≤ 1 := by
    rw [← sum_sdiff_eq_sub (hsub x hx)]
    have hsmall : C x \ O x ⊆ {⌊x⌋₊} := by
      intro p hp
      obtain ⟨hpC, hpO⟩ := mem_sdiff.mp hp
      obtain ⟨hpX, hprime⟩ := (hc p x hx).mp hpC
      have heq : x = p := le_antisymm (le_of_not_gt fun h => hpO ((ho p x).mpr ⟨hprime, h⟩)) hpX
      simp [heq]
    calc
      _ ≤ ∑ p ∈ C x \ O x, (1 : ℝ) :=
        norm_sum_le_of_le _ (fun p _ => DirichletCharacter.norm_le_one χ _)
      _ ≤ ∑ _p ∈ ({⌊x⌋₊} : Finset ℕ), (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsmall (fun _ _ _ => zero_le_one)
      _ = _ := by simp
  have hoZY : O Z ⊆ O Y := by
    intro p hp
    obtain ⟨hprime, hp⟩ := (ho p Z).mp hp
    exact (ho p Y).mpr ⟨hprime, hp.trans_le hZY⟩
  have hdiff : primesIco Z Y = O Y \ O Z := by
    ext p
    simp only [mem_sdiff, ho, primesIco, mem_filter, mem_range, Nat.lt_ceil]
    grind
  calc
    _ ≤ ∑ χ ∈ A, (‖(∑ p ∈ C Y, χ (p : ZMod r)) - ∑ p ∈ C Z, χ (p : ZMod r)‖ + 2) := by
      apply sum_le_sum
      intro χ _
      rw [hdiff, sum_sdiff_eq_sub hoZY]
      let a := fun x => ∑ p ∈ O x, χ (p : ZMod r)
      let b := fun x => ∑ p ∈ C x, χ (p : ZMod r)
      change ‖a Y - a Z‖ ≤ ‖b Y - b Z‖ + 2
      have hYb : ‖a Y - b Y‖ ≤ 1 := by rw [norm_sub_rev]; exact hboundary χ Y (hZ.trans hZY)
      have hZb := hboundary χ Z hZ
      change ‖b Z - a Z‖ ≤ 1 at hZb
      calc
        _ = ‖(a Y - b Y) + (b Y - b Z) + (b Z - a Z)‖ := by congr 1; abel
        _ ≤ ‖a Y - b Y‖ + ‖b Y - b Z‖ + ‖b Z - a Z‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
    _ = _ := by simp [sum_add_distrib, C, nsmul_eq_mul, mul_comm]

/-- Numerical budget for the aggregate prime term in Yamada eqs 101 and 102.
Here t is log Y and ell is log D star. Keeping the tenth power saving
through the cofactor sum covers this term by a third of the small sector budget. -/
theorem eq102_aggregate_budget (t ℓ : ℝ) (ht : exp 33 ≤ t)
    (hℓ : 0 ≤ ℓ) (hℓt : ℓ ≤ 5 * t) :
    4 * (ℓ + 1) * (log (t ^ 10) + 1) / (1000 * t ^ 10) ≤
      exp (-146) / (3 * t ^ 4) := by
  have ht1 : 1 ≤ t := (one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 33)).trans ht
  have hp : 0 < t := by linarith
  have hs : 0 < sqrt t := sqrt_pos_of_pos hp
  have hlog : log (t ^ 10) + 1 ≤ 20 * sqrt t := by
    rw [log_pow]
    have h := log_le_sub_one_of_pos hs
    rw [log_sqrt hp.le] at h
    push_cast
    linarith
  have hs16 : exp 16 ≤ sqrt t := by
    apply le_sqrt_of_sq_le
    rw [← exp_nat_mul]
    exact (exp_le_exp.mpr (by norm_num)).trans ht
  have h148 : exp 148 ≤ t ^ 4 * sqrt t := by
    have hh := mul_le_mul (pow_le_pow_left₀ (exp_nonneg _) ht 4) hs16
      (exp_nonneg _) (pow_nonneg hp.le 4)
    rw [← exp_nat_mul, ← exp_add] at hh
    convert hh using 1 <;> norm_num
  have h2 : (2 : ℝ) ≤ exp (-146) * (t ^ 4 * sqrt t) := by
    have hh := mul_le_mul_of_nonneg_left h148 (exp_nonneg (-146 : ℝ))
    rw [← exp_add] at hh
    norm_num at hh
    linarith [add_one_le_exp (2 : ℝ)]
  have hfac : ℓ + 1 ≤ 6 * t := by linarith
  have hprod : (ℓ + 1) * (log (t ^ 10) + 1) ≤ 6 * t * (20 * sqrt t) :=
    mul_le_mul hfac hlog (by linarith [log_nonneg (one_le_pow₀ ht1 (n := 10))]) (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 4 * (6 * t * (20 * sqrt t)) * (3 * t ^ 4) := by
      nlinarith only [mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (12 : ℝ) * t ^ 4)]
    _ ≤ exp (-146) * (1000 * t ^ 10) := by
      calc
        _ ≤ 2 * (1000 * t ^ 5 * sqrt t) := by nlinarith only [show 0 ≤ t ^ 5 * sqrt t by positivity]
        _ ≤ (exp (-146) * (t ^ 4 * sqrt t)) * (1000 * t ^ 5 * sqrt t) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = exp (-146) * (1000 * t ^ 10) := by
          rw [show exp (-146 : ℝ) * (t ^ 4 * sqrt t) * (1000 * t ^ 5 * sqrt t) =
            exp (-146) * (1000 * t ^ 9 * (sqrt t * sqrt t)) by ring, mul_self_sqrt hp.le]
          ring

/-- Closed prime prefixes at both endpoints suffice for the small conductor
interval input. The prefix estimates carry the coefficient from Yamada
page 23 before eq 101. The two endpoint errors are absorbed explicitly. -/
theorem eq101_interval_of_prefix_bounds {r : ℕ} [NeZero r]
    (A : Finset (DirichletCharacter ℂ r)) (Z Y : ℝ)
    (hZ : exp 10 ≤ Z) (hZY : Z ≤ Y) (ht : exp 33 ≤ log Y)
    (hr : (r : ℝ) ≤ log Y ^ 10)
    (hYsum : ∑ χ ∈ A, ‖∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ (p : ZMod r)‖ ≤
      (1 / 10000 : ℝ) * Y / log Y ^ 10)
    (hZsum : ∑ χ ∈ A, ‖∑ p ∈ Nat.primesLE ⌊Z⌋₊, χ (p : ZMod r)‖ ≤
      (1 / 10000 : ℝ) * Z / log Z ^ 10) :
    ∑ χ ∈ A, ‖∑ p ∈ primesIco Z Y, χ (p : ZMod r)‖ ≤ Y / (1000 * log Y ^ 10) := by
  let t := log Y
  let u := log Z
  have hZp : 0 < Z := (exp_pos _).trans_le hZ
  have hYp := hZp.trans_le hZY
  have hu : 10 ≤ u := by simpa [u] using log_le_log (exp_pos _) hZ
  have hut : u ≤ t := log_le_log hZp hZY
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := hu0.trans_le hut
  have hmono : Z / u ^ 10 ≤ Y / t ^ 10 := by
    have hdiff : 10 * log (t / u) ≤ t - u := by
      have h := log_le_sub_one_of_pos (div_pos ht0 hu0)
      have hru : t / u - 1 = (t - u) / u := by field_simp
      rw [hru] at h
      linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hut) (by norm_num : (0 : ℝ) < 10) hu]
    have hh := exp_le_exp.mpr hdiff
    rw [show (10 : ℝ) = (10 : ℕ) by norm_num, exp_nat_mul,
      exp_log (div_pos ht0 hu0), exp_sub, exp_log hYp, exp_log hZp, div_pow] at hh
    exact (div_le_div_iff₀ (pow_pos hu0 _) (pow_pos ht0 _)).mpr
      (by linarith [(div_le_div_iff₀ (pow_pos hu0 _) hZp).mp hh])
  have hcard : (A.card : ℝ) ≤ t ^ 10 := by
    have hA : A.card ≤ r := (card_le_univ A).trans (by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      apply Nat.totient_le)
    exact (by exact_mod_cast hA : (A.card : ℝ) ≤ r).trans hr
  have hbig : (1000000000 : ℝ) ≤ t := by
    have hh := pow_div_factorial_le_exp 33 (by norm_num : (0 : ℝ) ≤ 33) 13
    norm_num at hh
    linarith
  have hpow : 2500 * t ^ 20 ≤ Y := by
    have hh := pow_div_factorial_le_exp t ht0.le 24
    rw [exp_log hYp] at hh
    refine le_trans ?_ hh
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 24)).mpr
    have hf : 2500 * (Nat.factorial 24 : ℝ) ≤ t ^ 4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000000) hbig 4
      norm_num at h ⊢
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left hf (pow_nonneg ht0.le 20)]
  have hends : 2 * A.card ≤ (8 / 10000 : ℝ) * Y / t ^ 10 := by
    apply (le_div_iff₀ (pow_pos ht0 10)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcard (pow_nonneg ht0.le 10), hpow]
  have hdiffsum : (∑ χ ∈ A, ‖(∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ (p : ZMod r)) -
      ∑ p ∈ Nat.primesLE ⌊Z⌋₊, χ (p : ZMod r)‖) ≤
      (∑ χ ∈ A, ‖∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ (p : ZMod r)‖) +
      ∑ χ ∈ A, ‖∑ p ∈ Nat.primesLE ⌊Z⌋₊, χ (p : ZMod r)‖ := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => norm_sub_le .. 
  have hZsum' : (∑ χ ∈ A, ‖∑ p ∈ Nat.primesLE ⌊Z⌋₊, χ (p : ZMod r)‖) ≤
      (1 / 10000 : ℝ) * (Y / t ^ 10) := by
    refine hZsum.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmono (by norm_num)
  refine (eq101_closed_prefix_bound A Z Y hZp.le hZY).trans ?_
  have hh := add_le_add (hdiffsum.trans (add_le_add hYsum hZsum')) hends
  convert hh using 1 <;> dsimp only [t] <;> ring

/-- Contribution of one prime to one modulus in Yamada page 22 eq 99.
The estimate also applies to composite factors p. -/
theorem single_factor_residue_error (d a p : ℕ) (hd : 0 < d) (ha : a.Coprime d)
    (c : ℕ → ℝ) (X : ℝ) (hX : 0 ≤ X) (hc : ∀ n, |c n| ≤ 1) :
    |(∑ n ∈ Ico 1 ⌈X⌉₊, if n * p ≡ a [MOD d] then c n else 0) -
      (1 / (d.totient : ℝ)) *
        ∑ n ∈ Ico 1 ⌈X⌉₊, if (n * p).Coprime d then c n else 0| ≤
      2 * X / d.totient + 2 := by
  classical
  let I := Ico 1 ⌈X⌉₊
  let A := I.filter (fun n => n * p ≡ a [MOD d])
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hI : (I.card : ℝ) ≤ X := by
    simp only [I, Nat.card_Ico]
    rcases Nat.eq_zero_or_pos ⌈X⌉₊ with h | h
    · simpa [h] using hX
    · rw [Nat.cast_sub h]; push_cast; linarith [Nat.ceil_lt_add_one hX]
  have hA : (A.card : ℝ) ≤ X / d + 2 := by
    rcases A.eq_empty_or_nonempty with hem | ⟨m, hm⟩
    · rw [hem]; simp; positivity
    have hm' := (mem_filter.mp hm).2
    have hpc : p.Coprime d := (Nat.coprime_mul_iff_left.mp
      (show (m*p).Coprime d from hm'.gcd_eq.trans ha)).2
    have hsub : A ⊆ (range ⌈X⌉₊).filter (fun n => n ≡ m [MOD d]) := by
      intro n hn
      obtain ⟨hnI, hnm⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hnI).2,
        (hnm.trans hm'.symm).cancel_right_of_coprime hpc.symm⟩
    have hcount : A.card ≤ ⌈X⌉₊ / d + 1 := by
      refine (card_le_card hsub).trans ?_
      rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
      split_ifs <;> omega
    have hceil : (⌈X⌉₊ : ℝ) / d ≤ (X + 1) / d :=
      div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hX).le hdp.le
    calc
      _ ≤ ((⌈X⌉₊ / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcount
      _ ≤ (X + 1) / d + 1 := by linarith [Nat.cast_div_le (m := ⌈X⌉₊) (n := d) (α := ℝ)]
      _ ≤ _ := by
        rw [add_div]
        linarith [(div_le_one hdp).2 hd1]
  have hcoeff (T : Finset ℕ) : |∑ n ∈ T, c n| ≤ T.card := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa using sum_le_sum (s := T) fun n _ => hc n
  have hB : |∑ n ∈ I, if (n * p).Coprime d then c n else 0| ≤ X := by
    rw [← sum_filter]
    refine (hcoeff _).trans (le_trans ?_ hI)
    exact_mod_cast card_filter_le I _
  rw [← sum_filter]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (d.totient : ℝ))]
  have hA' := (hcoeff A).trans hA
  have hq : X / d ≤ X / d.totient := div_le_div_of_nonneg_left hX hφ (by exact_mod_cast Nat.totient_le d)
  have hh := add_le_add hA' (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1 / (d.totient : ℝ)))
  change |∑ n ∈ A, c n| + (1 / (d.totient : ℝ)) *
    |∑ n ∈ I, if (n * p).Coprime d then c n else 0| ≤ _
  linarith only [hh, hq, show 1 / (d.totient : ℝ) * X = X / d.totient by ring,
    show 2 * X / (d.totient : ℝ) = 2 * (X / d.totient) by ring]

/-- At nonprime endpoints the deletion of one prime can change the
aggregate character sum by more than one. This finite test isolates
the cofactor term of Yamada page 23 eq 101. -/
theorem eq101_cofactor_example :
    let A := (univ : Finset (DirichletCharacter ℂ 5)).filter (fun χ => χ.IsPrimitive)
    let P := primesIco 10 20
    (∑ χ ∈ A, ‖∑ p ∈ P, χ (p : ZMod 5)‖) + (11 : ℕ).primeFactors.card <
      ∑ χ ∈ A, ‖∑ p ∈ P.filter (fun p => ¬ p ∣ 11), χ (p : ZMod 5)‖ := by
  classical
  haveI : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  let A := (univ : Finset (DirichletCharacter ℂ 5)).filter (fun χ => χ.IsPrimitive)
  let P := primesIco 10 20
  have hP : P = {11,13,17,19} := by
    ext n
    simp only [P, primesIco, mem_filter, mem_range, Nat.lt_ceil, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hhi,hpr,hlo⟩
      have hlo' : 10 ≤ n := by exact_mod_cast hlo
      have hhi' : n < 20 := by exact_mod_cast hhi
      interval_cases n <;> norm_num at *
    · rintro (rfl|rfl|rfl|rfl) <;> norm_num
  have hQ : P.filter (fun p => ¬ p ∣ 11) = {13,17,19} := by rw [hP]; decide
  have hA : A = univ.erase 1 := by
    ext χ
    simp only [A, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      have hh := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp heq
      change χ.conductor = 5 at h
      omega
    · intro h
      exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp χ.conductor_dvd_level).resolve_left
        (fun h1 => h ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h1))
  have hcard : A.card = 3 := by
    rw [hA, card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  have huniv : (univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide
  have h11 : (11 : ZMod 5) = 1 := by decide
  have h13 : (13 : ZMod 5) = 3 := by decide
  have h17 : (17 : ZMod 5) = 2 := by decide
  have h19 : (19 : ZMod 5) = 4 := by decide
  have hu0 : (0 : ZMod 5) ∉ ({1,2,3,4} : Finset (ZMod 5)) := by decide
  have hu1 : (1 : ZMod 5) ∉ ({2,3,4} : Finset (ZMod 5)) := by decide
  have hu2 : (2 : ZMod 5) ∉ ({3,4} : Finset (ZMod 5)) := by decide
  have hu3 : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
  have hzero (χ : DirichletCharacter ℂ 5) (hχ : χ ∈ A) : (∑ p ∈ P, χ (p : ZMod 5)) = 0 := by
    have h := MulChar.sum_eq_zero_of_ne_one (show χ ≠ 1 from (mem_erase.mp (hA ▸ hχ)).1)
    rw [huniv] at h
    rw [hP]
    simp only [sum_insert hu0, sum_insert hu1, sum_insert hu2, sum_insert hu3, sum_singleton, MulChar.map_zero, map_one, zero_add] at h
    norm_num [Finset.sum_insert, h11, h13, h17, h19, map_one] at ⊢
    simp only [h11,h13,h17,h19,map_one,MulChar.map_zero,zero_add] at h ⊢
    linear_combination h
  have hone (χ : DirichletCharacter ℂ 5) (hχ : χ ∈ A) :
      ‖∑ p ∈ P.filter (fun p => ¬ p ∣ 11), χ (p : ZMod 5)‖ = 1 := by
    have hh := hzero χ hχ
    rw [hP] at hh
    rw [hQ]
    norm_num [Finset.sum_insert, h11, h13, h17, h19, map_one] at hh ⊢
    simp only [h11,h13,h17,h19,map_one] at hh ⊢
    have heq : (χ 3 + (χ 2 + χ 4)) = -1 := by linear_combination hh
    rw [heq]; norm_num
  change (∑ χ ∈ A, _) + _ < ∑ χ ∈ A, _
  rw [sum_congr rfl fun χ hχ => hone χ hχ]
  simp only [sum_const, nsmul_eq_mul, mul_one, hcard]
  have hz : (∑ χ ∈ A, ‖∑ p ∈ P, χ (p : ZMod 5)‖) = 0 :=
    sum_eq_zero fun χ hχ => by rw [hzero χ hχ, norm_zero]
  rw [hz, Nat.Prime.primeFactors (by decide : Nat.Prime 11)]
  norm_num

/-- Constant coefficients reduce each prime and modulus in Yamada page 22
eq 99 to the difference of two residue counts. The bound is independent
of the length of the integer interval. -/
theorem one_factor_constant_discrepancy (K d a p : ℕ) (hd : 0 < d) (ha : a.Coprime d) :
    |(∑ n ∈ Ico 1 K, if n * p ≡ a [MOD d] then (1 : ℝ) else 0) -
      (1 / (d.totient : ℝ)) *
        ∑ n ∈ Ico 1 K, if (n * p).Coprime d then (1 : ℝ) else 0| ≤ 1 := by
  classical
  let I := Ico 1 K
  let U := (range d).filter (fun u => d.Coprime u)
  let C (u : ℕ) := (I.filter (fun n => n % d = u)).card
  let M : ℝ := ((K-1) / d : ℕ)
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hU : U.card = d.totient := rfl
  by_cases hpc : p.Coprime d
  case neg =>
    have hfalse (n : ℕ) : ¬ n*p ≡ a [MOD d] := fun h =>
      hpc (Nat.coprime_mul_iff_left.mp (h.gcd_eq.trans ha : (n*p).Coprime d)).2
    simp [hfalse,Nat.coprime_mul_iff_left,hpc]
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime p d).mpr hpc
  let b := ((a : ZMod d) * ↑v⁻¹).val
  have hb : b < d := ZMod.val_lt _
  have hbsol : b * p ≡ a [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [b, ← hv, mul_assoc]
  have hsol (n : ℕ) : n*p ≡ a [MOD d] ↔ n % d = b := by
    constructor
    · intro h
      have hh := (h.trans hbsol.symm).cancel_right_of_coprime hpc.symm
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb] using hh
    · intro h
      exact (show n ≡ b [MOD d] by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb] using h).mul_right p |>.trans hbsol
  have hC (u : ℕ) (hu : u < d) : M ≤ (C u : ℝ) ∧ (C u : ℝ) ≤ M+1 := by
    let v := u+d-1
    have hv : v+1 ≡ u [MOD d] := by
      rw [show v+1=u+d by dsimp [v]; omega]
      simp [Nat.ModEq]
    have hshift (n : ℕ) : (1+n)%d=u ↔ n ≡ v [MOD d] := by
      rw [add_comm 1]
      change ((n+1)%d=u) ↔ _
      rw [← Nat.mod_eq_of_lt hu]
      change (n+1 ≡ u [MOD d]) ↔ _
      exact ⟨fun h => Nat.ModEq.rfl.add_right_cancel (h.trans hv.symm),
        fun h => (h.add_right 1).trans hv⟩
    have heq : C u = (K-1).count (fun n => n ≡ v [MOD d]) := by
      have hsum : (∑ n ∈ Ico 1 K, if n%d=u then (1 : ℕ) else 0) =
          ∑ n ∈ range (K-1), if n ≡ v [MOD d] then 1 else 0 := by
        rw [sum_Ico_eq_sum_range]
        exact sum_congr rfl fun n _ => if_congr (hshift n) rfl rfl
      simpa only [sum_boole, Nat.cast_id, Nat.count_eq_card_filter_range] using hsum
    rw [heq,Nat.count_modEq_card _ hd]
    dsimp only [M]
    split_ifs <;> push_cast <;> constructor <;> linarith
  let B := I.filter (fun n => n.Coprime d)
  have hfiber : B.card = ∑ u ∈ U, C u := by
    have hmap : Set.MapsTo (fun n : ℕ => n%d) (B : Set ℕ) (U : Set ℕ) := by
      intro n hn
      have h := (mem_filter.mp hn).2
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
        (show (n%d).Coprime d from (Nat.mod_modEq n d).gcd_eq.trans h).symm⟩
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro u hu
    congr 1
    ext n
    simp only [B,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hn,eq⟩
      have huc := (mem_filter.mp hu).2.symm
      have hnc : n.Coprime d := (Nat.mod_modEq n d).gcd_eq.symm.trans (eq ▸ huc)
      exact ⟨⟨hn,hnc⟩,eq⟩
  have havg : M ≤ (1 / (d.totient : ℝ)) * B.card ∧
      (1 / (d.totient : ℝ)) * B.card ≤ M+1 := by
    have hl := sum_le_sum (s := U) (f := fun _ => M) fun u hu => (hC u (mem_range.mp (mem_filter.mp hu).1)).1
    have hh := sum_le_sum (s := U) (g := fun _ => M+1) fun u hu => (hC u (mem_range.mp (mem_filter.mp hu).1)).2
    simp only [sum_const,nsmul_eq_mul,hU,← Nat.cast_sum,← hfiber] at hl hh
    constructor
    · rw [one_div, ← div_eq_inv_mul]
      exact (le_div_iff₀ hφ).2 (by linarith)
    · rw [one_div, ← div_eq_inv_mul]
      exact (div_le_iff₀ hφ).2 (by linarith)
  have good (n : ℕ) : (n*p).Coprime d ↔ n.Coprime d :=
    ⟨fun h => (Nat.coprime_mul_iff_left.mp h).1, fun h => Nat.coprime_mul_iff_left.mpr ⟨h,hpc⟩⟩
  simp only [hsol,good,sum_boole]
  change |(C b : ℝ) - (1 / (d.totient : ℝ)) * B.card| ≤ 1
  have hh := hC b hb
  exact abs_le.mpr ⟨by linarith [havg.2,hh.1], by linarith [havg.1,hh.2]⟩

/-- The unreduced prime interval of Yamada page 22 eq 99 is allowed with
constant coefficients on the range Y at most X. The estimate uses residue
class counts alone. -/
theorem lemma72_constant_of_le (q₁ : ℕ) (res : ℕ → ℕ) (X Y Z : ℝ)
    (ha : ∀ d, 0 < d → (res d).Coprime d) (hY : 0 < Y) (hYX : Y ≤ X)
    (ht : exp 24 ≤ log Y) : Lemma72At q₁ (fun _ => 1) res X Y Z := by
  classical
  let t := log Y
  let D := sqrt (X*Y) / t^10
  let S := (range ⌈D⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d)
  let I := Ico 1 ⌈X⌉₊
  let P := primesIco Z Y
  have hXp := hY.trans_le hYX
  have ht0 : 0 < t := (exp_pos _).trans_le ht
  have hD : 0 ≤ D := div_nonneg (sqrt_nonneg _) (pow_nonneg ht0.le _)
  have hcard (u : ℝ) (hu : 0 ≤ u) : ((Ico 1 ⌈u⌉₊).card : ℝ) ≤ u := by
    simp only [Nat.card_Ico]
    rcases Nat.eq_zero_or_pos ⌈u⌉₊ with h | h
    · simpa [h] using hu
    · rw [Nat.cast_sub h]; push_cast; linarith [Nat.ceil_lt_add_one hu]
  have hS : (S.card : ℝ) ≤ D := by
    refine le_trans ?_ (hcard D hD)
    exact_mod_cast card_le_card (show S ⊆ Ico 1 ⌈D⌉₊ from fun d hd =>
      mem_Ico.mpr ⟨(mem_filter.mp hd).2.1, mem_range.mp (mem_filter.mp hd).1⟩)
  have hP : (P.card : ℝ) ≤ Y := by
    refine le_trans ?_ (hcard Y hY.le)
    exact_mod_cast card_le_card (show P ⊆ Ico 1 ⌈Y⌉₊ from fun p hp =>
      mem_Ico.mpr ⟨(mem_filter.mp hp).2.1.pos, mem_range.mp (mem_filter.mp hp).1⟩)
  have hper (d : ℕ) (hd : d ∈ S) :
      |(∑ n ∈ I, ∑ p ∈ P, if n * p ≡ res d [MOD d] then (1 : ℝ) else 0) -
        (1 / (d.totient : ℝ)) * ∑ n ∈ I, ∑ p ∈ P,
          if Nat.Coprime (n * p) d then (1 : ℝ) else 0| ≤ (P.card : ℝ) := by
    rw [sum_comm (s := I) (t := P),sum_comm (s := I) (t := P),mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hd0 := (mem_filter.mp hd).2.1
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := P) fun p _ =>
      one_factor_constant_discrepancy ⌈X⌉₊ d (res d) p hd0 (ha d hd0)
  have hs : sqrt (X*Y) ≤ X := sqrt_le_iff.mpr ⟨hXp.le,by nlinarith [mul_le_mul_of_nonneg_left hYX hXp.le]⟩
  have hcoef : (1 : ℝ) ≤ exp (-144) * t^6 := by
    calc
      1 = exp (-144) * exp 24^6 := by rw [← exp_nat_mul, ← exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ht 6) (exp_pos _).le
  unfold Lemma72At
  calc
    _ ≤ ∑ d ∈ S, (P.card : ℝ) := sum_le_sum hper
    _ = (S.card : ℝ) * P.card := by simp
    _ ≤ X / t^10 * Y := mul_le_mul
      (hS.trans (div_le_div_of_nonneg_right hs (by positivity))) hP (by positivity) (by positivity)
    _ ≤ _ := by
      change X / t^10 * Y ≤ exp (-144)*X*Y/t^4
      field_simp
      linarith only [hcoef]

end LeanLab.ChenExplicit.D1552
