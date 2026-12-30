/-
Jia 1996 page 283 display 59, using page 260 Lemma 19.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp578b.pair_rough_transfer into the display 59 specialization LEAF and the
shared Lemma 19 block union LEAF of Feed578bBlocks. Both remain OPEN.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Feed578bBlocks
import LeanLab.SchnirelmannGoldbach.S1.Final

namespace LeanLab.Languasco2004.Feed578bPair
open Finset Real Decomp279a Decomp316a Source565 Decomp565d Feed578bBlocks
noncomputable section
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000

private theorem prime_interval_card_le_k7q2 (M : ℕ) (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (((range M).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b)).card : ℝ) ≤
      Real.log 4 * b / Real.log a := by
  set S := (range M).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b) with hS
  (have hb0 : 0 < b := lt_of_lt_of_le (by linarith) hab); (have hloga : 0 < Real.log a := Real.log_pos ha); (have hsub : S ⊆ Nat.primesLE ⌊b⌋₊ := by intro p hp; rw [hS, mem_filter] at hp; exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2.2.2, hp.2.1⟩); (have hsum_le : (∑ p ∈ S, Real.log p) ≤ Chebyshev.theta b := by rw [Chebyshev.theta_eq_sum_primesLE]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by rw [Nat.mem_primesLE] at hp; exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)))
  have hcard_le : (S.card : ℝ) * Real.log a ≤ ∑ p ∈ S, Real.log p := by
    calc (S.card : ℝ) * Real.log a = ∑ _p ∈ S, Real.log a := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          rw [hS, mem_filter] at hp
          exact (Real.log_lt_log (by linarith) hp.2.2.1).le
  (have htheta := Chebyshev.theta_le_log4_mul_x (x := b) hb0.le); (have hmain : (S.card : ℝ) * Real.log a ≤ Real.log 4 * b := hcard_le.trans (hsum_le.trans htheta)); rw [le_div_iff₀ hloga]; exact hmain
private theorem prime_interval_recip_le_k7q2 (M : ℕ) (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (∑ p ∈ (range M).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b),
        (1 : ℝ) / (p : ℝ)) ≤ Real.log 4 * b / (a * Real.log a) := by
  set S := (range M).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b) with hS
  (have hb0 : 0 < b := lt_of_lt_of_le (by linarith) hab); (have ha0 : 0 < a := by linarith); (have hloga : 0 < Real.log a := Real.log_pos ha); (have hsub : S ⊆ Nat.primesLE ⌊b⌋₊ := by intro p hp; rw [hS, mem_filter] at hp; exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2.2.2, hp.2.1⟩); (have hsum_le : (∑ p ∈ S, Real.log p) ≤ Chebyshev.theta b := by rw [Chebyshev.theta_eq_sum_primesLE]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by rw [Nat.mem_primesLE] at hp; exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)))
  have hterm : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ Real.log p / (a * Real.log a) := by
    intro p hp; rw [hS, mem_filter] at hp; (have hpa : a < (p : ℝ) := hp.2.2.1); (have hp0 : 0 < (p : ℝ) := by linarith); (have hlp : Real.log a ≤ Real.log p := (Real.log_lt_log ha0 hpa).le); (have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / a := by exact one_div_le_one_div_of_le ha0 hpa.le)
    have h2 : (1 : ℝ) / a ≤ Real.log p / (a * Real.log a) := by
      rw [div_le_div_iff₀ ha0 (mul_pos ha0 hloga)]
      calc 1 * (a * Real.log a) = a * Real.log a := by ring
        _ ≤ a * Real.log p := mul_le_mul_of_nonneg_left hlp ha0.le
        _ = Real.log p * a := by ring
    exact h1.trans h2
  calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ ∑ p ∈ S, Real.log p / (a * Real.log a) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ S, Real.log p) / (a * Real.log a) := by rw [Finset.sum_div]
    _ ≤ Chebyshev.theta b / (a * Real.log a) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ ≤ Real.log 4 * b / (a * Real.log a) :=
        div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (x := b) hb0.le) (by positivity)
private theorem primeCounting_upper_k7q2 (x : ℝ) (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (2 * Real.log 4 + 4) * x / Real.log x := by
  set n := ⌊x⌋₊ with hn
  (have hx0 : 0 < x := by linarith); (have hlogx : 0 < Real.log x := Real.log_pos hx)
  set y := Real.sqrt x with hy
  (have hy1 : 1 < y := by rw [hy, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hx); (have hy0 : 0 < y := by linarith); (have hlogy : Real.log y = Real.log x / 2 := by rw [hy, Real.log_sqrt hx0.le])
  set S := Nat.primesLE n with hS
  have hcard : (Nat.primeCounting n : ℝ) = (S.card : ℝ) := by rw [← Nat.primesLE_card_eq_primeCounting n]
  set A := S.filter (fun p : ℕ => (p : ℝ) ≤ y) with hA
  set B := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y) with hB
  (have hsplit : (S.card : ℕ) = A.card + B.card := by rw [hA, hB]; exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun p : ℕ => (p : ℝ) ≤ y)).symm); (have hAsub : A ⊆ range (⌊y⌋₊ + 1) := by intro p hp; rw [hA, mem_filter] at hp; rw [hS, Nat.mem_primesLE] at hp; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2))); (have hAcard : (A.card : ℝ) ≤ 2 * y := by (have h1 : A.card ≤ ⌊y⌋₊ + 1 := (Finset.card_le_card hAsub).trans_eq (Finset.card_range _)); (have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le); (have h3 : (A.card : ℝ) ≤ (⌊y⌋₊ + 1 : ℕ) := by exact_mod_cast h1); push_cast at h3; linarith)
  have hBsum : (∑ p ∈ B, Real.log p) ≤ Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_primesLE]; apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp; rw [hB, mem_filter] at hp; exact hp.1
    · intro p hp _; rw [Nat.mem_primesLE] at hp; exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  have hBconst : (B.card : ℝ) * (Real.log x / 2) ≤ ∑ p ∈ B, Real.log p := by
    calc (B.card : ℝ) * (Real.log x / 2) = ∑ _p ∈ B, (Real.log x / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          rw [hB, mem_filter] at hp
          have hpy : y < (p : ℝ) := lt_of_not_ge hp.2
          have := Real.log_lt_log hy0 hpy
          rw [hlogy] at this
          exact this.le
  have hBcard : (B.card : ℝ) ≤ 2 * Real.log 4 * x / Real.log x := by
    (have hmain : (B.card : ℝ) * (Real.log x / 2) ≤ Real.log 4 * x := hBconst.trans (hBsum.trans (Chebyshev.theta_le_log4_mul_x (x := x) hx0.le))); (have hdiv : (B.card : ℝ) ≤ (Real.log 4 * x) / (Real.log x / 2) := (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hmain))
    calc (B.card : ℝ) ≤ (Real.log 4 * x) / (Real.log x / 2) := hdiv
      _ = 2 * Real.log 4 * x / Real.log x := by
          rw [div_div_eq_mul_div]
          ring
  have hybound : y * Real.log x ≤ 2 * x := by
    (have hlogy_le : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0); (have h2log : Real.log x = 2 * Real.log y := by rw [hlogy]; ring)
    calc y * Real.log x = y * (2 * Real.log y) := by rw [h2log]
      _ ≤ y * (2 * y) := mul_le_mul_of_nonneg_left (by linarith) hy0.le
      _ = 2 * (y * y) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt hx0.le]
  (have hy_div : y ≤ 2 * x / Real.log x := by rw [le_div_iff₀ hlogx]; exact hybound); (have htotal : (Nat.primeCounting n : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by rw [hcard, hsplit]; push_cast; ring); rw [htotal]
  have hsum : (A.card : ℝ) + (B.card : ℝ) ≤ (2 * Real.log 4 + 4) * x / Real.log x := by
    have hA2 : (A.card : ℝ) ≤ 4 * x / Real.log x := by
      have h2y : 2 * y ≤ 4 * x / Real.log x := by
        calc 2 * y ≤ 2 * (2 * x / Real.log x) :=
              mul_le_mul_of_nonneg_left hy_div (by norm_num)
          _ = 4 * x / Real.log x := by ring
      exact hAcard.trans h2y
    (have hB2 : (B.card : ℝ) ≤ (2 * Real.log 4) * x / Real.log x := hBcard); (have heq : (2 * Real.log 4 + 4) * x / Real.log x = 4 * x / Real.log x + (2 * Real.log 4) * x / Real.log x := by ring); rw [heq]; exact add_le_add hA2 hB2
  exact hsum
private theorem tel_prod_k7q2 (N : ℕ) :
    (∏ n ∈ Icc 2 (N + 2), (1 - 1 / (n : ℝ) ^ 2)) =
      (N + 3 : ℕ) / (2 * ((N + 2 : ℕ) : ℝ)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show N.succ + 2 = (N + 2) + 1 by omega, prod_Icc_succ_top (by omega), ih]
    push_cast
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
private theorem prod_lower_k7q2 (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n) :
    (1 / 2 : ℝ) ≤ ∏ n ∈ s, (1 - 1 / (n : ℝ) ^ 2) := by
  (let N := s.sup id); (have hsub : s ⊆ Icc 2 (N + 2) := by intro n hn; exact mem_Icc.mpr ⟨hs n hn, (Finset.le_sup (f := id) hn).trans (by omega)⟩); (have hprod := Finset.prod_le_prod_of_subset_of_le_one₀ hsub (f := fun n : ℕ => (1 - 1 / (n : ℝ) ^ 2)) (fun n hn => by (have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1); rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) (fun n hn _ => sub_le_self _ (by positivity))); rw [tel_prod_k7q2 N] at hprod; apply le_trans ?_ hprod; rw [le_div_iff₀ (by positivity)]; push_cast; linarith
private theorem finite_lower_k7q2 (n : ℕ) (he : Even n) (s : Finset Nat.Primes) :
    (1 / 2 : ℝ) ≤
      ∏ p ∈ s, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  set t := s.filter (fun p : Nat.Primes => ¬ (p : ℕ) ∣ n) with ht
  have hodd : ∀ p ∈ t, 3 ≤ (p : ℕ) := by intro p hp; (have hnot := (Finset.mem_filter.mp hp).2); (have he2 : 2 ∣ n := even_iff_two_dvd.mp he); (have h2 := p.property.two_le); by_contra hlt; push_neg at hlt; (have hpp : (p : ℕ) = 2 := by omega); exact hnot (hpp ▸ he2)
  have hsplit : (∏ p ∈ s, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2)) = ∏ p ∈ t, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    have hmul := Finset.prod_filter_mul_prod_filter_not (s := s)
      (f := fun p : Nat.Primes =>
        (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2))
      (p := fun p : Nat.Primes => (p : ℕ) ∣ n)
    simp only [← ht] at hmul; (have hone : (∏ p ∈ s.filter (fun p : Nat.Primes => (p : ℕ) ∣ n), (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2)) = 1 := by apply Finset.prod_eq_one; intro p hp; rw [ite_eq_left (Finset.mem_filter.mp hp).2]); rw [hone, one_mul] at hmul; rw [← hmul]; apply Finset.prod_congr rfl; intro p hp; (have hnp : ¬ (p : Nat.Primes).1 ∣ n := (Finset.mem_filter.mp hp).2); exact ite_eq_right hnp
  rw [hsplit]; (have hcast : ∀ p ∈ t, (1 - 1 / ((p : ℝ) - 1) ^ 2) = (1 - 1 / (((p : ℕ) - 1 : ℕ) : ℝ) ^ 2) := by intro p hp; (have h1 : 1 ≤ (p : ℕ) := p.property.one_le); rw [Nat.cast_sub h1, Nat.cast_one]); rw [Finset.prod_congr rfl hcast]
  have hbij : (∏ p ∈ t, (1 - 1 / (((p : ℕ) - 1 : ℕ) : ℝ) ^ 2)) = ∏ m ∈ t.image (fun p : Nat.Primes => (p : ℕ) - 1), (1 - 1 / (m : ℝ) ^ 2) := by
    refine Finset.prod_bij (fun p _ => (p : ℕ) - 1) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_image_of_mem _ hp
    · intro p hp q hq h; apply Subtype.ext; change (p : ℕ) - 1 = (q : ℕ) - 1 at h; (have hp3 := hodd p hp); (have hq3 := hodd q hq); omega
    · intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact ⟨p, hp, rfl⟩
    · intro p hp; rfl
  rw [hbij]; exact prod_lower_k7q2 (t.image (fun p : Nat.Primes => (p : ℕ) - 1)) (by intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; (have := hodd p hp); omega)
private theorem tprod_lower_k7q2 (n : ℕ) (he : Even n) :
    (1 / 2 : ℝ) ≤
      ∏' p : Nat.Primes, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  set f : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2 with hf; by_cases hm : Multipliable f
  · obtain ⟨a, ha⟩ := hm; rw [ha.tprod_eq]; exact le_hasProd_of_le_prod ha (fun s => finite_lower_k7q2 n he s)
  · rw [tprod_eq_one_of_not_multipliable hm]; norm_num
private theorem totient_ratio_k7q2 (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  (have hφpos : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hn)); (have hQpos : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by apply Finset.prod_pos; intro p hp; (have hp2 : 2 ≤ (p : ℕ) := (Nat.prime_of_mem_primeFactors hp).two_le); (have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2); linarith); (have hcast : (Nat.totient n : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by (have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors n)); rw [Nat.cast_mul, Nat.cast_prod] at h; rw [Nat.cast_mul] at h; rw [h]; congr 1; rw [Nat.cast_prod]; apply Finset.prod_congr rfl; intro p hp; (have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le); rw [Nat.cast_sub hp1, Nat.cast_one])
  have hratio : (∏ p ∈ n.primeFactors, (p : ℝ)) / (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) = (n : ℝ) / (Nat.totient n : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hQpos) (ne_of_gt hφpos)]
    calc (∏ p ∈ n.primeFactors, (p : ℝ)) * (Nat.totient n : ℝ) =
          (Nat.totient n : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) := by ring
      _ = (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := hcast
  rw [← hratio, Finset.prod_div_distrib]
private theorem singular_ge_half_totient_k7q2 (n : ℕ) (he : Even n) (hn0 : 0 < n) :
    (1 / 2 : ℝ) * ((n : ℝ) / (Nat.totient n : ℝ)) ≤ singular n := by
  have hT : (1 / 2 : ℝ) ≤ ∏' p : Nat.Primes,
      (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    tprod_lower_k7q2 n he
  (have hQ : (∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1))) = (n : ℝ) / (Nat.totient n : ℝ) := by rw [totient_ratio_k7q2 n hn0]; apply Finset.prod_congr rfl; intro p hp; (have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt); (have hne : (p : ℝ) - 1 ≠ 0 := by linarith); field_simp [hne]; ring); (have hratio0 : 0 ≤ (n : ℝ) / (Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr hn0).le); unfold singular; rw [hQ]; exact mul_le_mul_of_nonneg_right hT hratio0
private theorem gMult_le_k7q2 (Y : ℝ) (m : ℕ) (hm : 1 ≤ m) (hm2 : (m : ℝ) ≤ 2 * Y)
    (hY : (2 : ℝ) ^ 15 < Y) :
    ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card ≤ 28 := by
  set Z : ℝ := Y ^ (16 / 135 : ℝ) with hZdef
  (have hY0 : 0 < Y := by linarith); (have hZpos : 0 < Z := Real.rpow_pos_of_pos hY0 _); (have hZ9 : 2 * Y < Z ^ 9 := by (have hpow : Z ^ 9 = Y ^ (16 / 15 : ℝ) := by rw [hZdef, ← Real.rpow_natCast]; rw [← Real.rpow_mul hY0.le]; congr 1; norm_num); (have hlt : (2 : ℝ) < Y ^ (1 / 15 : ℝ) := by (have h1 : ((2 : ℝ) ^ 15) ^ (1 / 15 : ℝ) < Y ^ (1 / 15 : ℝ) := Real.rpow_lt_rpow (by norm_num) hY (by norm_num)); (have h2 : ((2 : ℝ) ^ 15) ^ (1 / 15 : ℝ) = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num); linarith); (have hadd : Y ^ (16 / 15 : ℝ) = Y * Y ^ (1 / 15 : ℝ) := by conv_lhs => rw [show (16 / 15 : ℝ) = 1 + 1 / 15 by norm_num]; rw [Real.rpow_add hY0, Real.rpow_one]); rw [hpow, hadd]; (have := mul_lt_mul_of_pos_left hlt hY0); linarith)
  set D := pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊ with hD
  set P := D.filter (fun pq => pq.1 * pq.2 ∣ m) with hPdef
  set T := m.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)) with hTdef
  have hm0 : m ≠ 0 := by omega
  have hTcard : T.card ≤ 8 := by
    by_contra hle; (have h9 : 9 ≤ T.card := by omega); obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (s := T) (n := 9) h9; (have hSne : S.Nonempty := Finset.card_pos.mp (by omega))
    have hprod_gt_all : ∀ u : Finset ℕ, (∀ p ∈ u, Z < (p : ℝ)) → u.Nonempty → Z ^ u.card < ∏ p ∈ u, (p : ℝ) := by
      intro u; induction u using Finset.induction_on with
      | empty => intro _ hu; exact absurd hu Finset.not_nonempty_empty
      | insert a t hat ih =>
        intro hu hne
        rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, pow_succ']
        have ha : Z < (a : ℝ) := hu a (mem_insert_self _ _)
        have hapos : 0 < (a : ℝ) := lt_trans hZpos ha
        by_cases ht : t.Nonempty
        · have htall : ∀ p ∈ t, Z < (p : ℝ) := fun p hp => hu p (mem_insert_of_mem hp)
          have hprod : Z ^ t.card < ∏ p ∈ t, (p : ℝ) := ih htall ht
          have hprodpos : 0 < ∏ p ∈ t, (p : ℝ) :=
            Finset.prod_pos (fun p hp => lt_trans hZpos (htall p hp))
          calc Z * Z ^ t.card < Z * ∏ p ∈ t, (p : ℝ) :=
                mul_lt_mul_of_pos_left hprod hZpos
            _ < (a : ℝ) * ∏ p ∈ t, (p : ℝ) :=
                mul_lt_mul_of_pos_right ha hprodpos
        · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
          subst ht0
          simpa using ha
    have hprod_gt : Z ^ 9 < ∏ p ∈ S, (p : ℝ) := by (have hall : ∀ p ∈ S, Z < (p : ℝ) := fun p hp => by (have hpT := hST hp); rw [hTdef, mem_filter] at hpT; exact hpT.2); (have h := hprod_gt_all S hall hSne); rw [hScard] at h; exact h
    have hSprod_dvd : (∏ p ∈ S, p) ∣ m := by
      have h1 : (∏ p ∈ S, p) ∣ (∏ p ∈ m.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p)
          (fun p hp => (mem_filter.mp (hST hp)).1)
      exact h1.trans (Nat.prod_primeFactors_dvd m)
    (have hSprod_le : (∏ p ∈ S, p) ≤ m := by exact Nat.le_of_dvd (by omega) hSprod_dvd); (have hSprod_leR : (∏ p ∈ S, (p : ℝ)) ≤ (m : ℝ) := by (have hcast : ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := by rw [Nat.cast_prod]); rw [← hcast]; exact_mod_cast hSprod_le); linarith
  have hlt_of_mem : ∀ pq ∈ P, pq.2 < pq.1 := by intro pq hpq; rw [hPdef, mem_filter] at hpq; obtain ⟨hpqD, _⟩ := hpq; rw [hD, pairDomain, Finset.product_eq_sprod, mem_filter, mem_product, mem_range] at hpqD; rcases hpqD with ⟨⟨_, _⟩, _, _, _, _, _, hmin, _, _, _⟩; (have hreal : (pq.2 : ℝ) < (pq.1 : ℝ) := hmin.trans_le (min_le_left _ _)); exact_mod_cast hreal
  have hmap : ∀ pq ∈ P, ({pq.1, pq.2} : Finset ℕ) ∈ T.powersetCard 2 := by
    intro pq hpq; rw [hPdef, mem_filter] at hpq; obtain ⟨hpqD, hdiv⟩ := hpq; rw [hD, pairDomain, Finset.product_eq_sprod, mem_filter, mem_product, mem_range] at hpqD; rcases hpqD with ⟨⟨_, _⟩, hp1, hZ1, _, hp2, hZ2, hmin, _, _, _⟩; (have hd1 : pq.1 ∣ m := (dvd_mul_right pq.1 pq.2).trans hdiv); (have hd2 : pq.2 ∣ m := (dvd_mul_left pq.2 pq.1).trans hdiv); (have hp1T : pq.1 ∈ T := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp1, hd1, hm0⟩, hZ1⟩); (have hp2T : pq.2 ∈ T := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp2, hd2, hm0⟩, hZ2⟩)
    have hsubpair : ({pq.1, pq.2} : Finset ℕ) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
      · exact hp1T
      · exact hp2T
    (have hne : pq.1 ≠ pq.2 := by (have hlt : (pq.2 : ℝ) < (pq.1 : ℝ) := hmin.trans_le (min_le_left _ _)); intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt); exact (Finset.mem_powersetCard).mpr ⟨hsubpair, Finset.card_pair hne⟩
  have hinj : Set.InjOn (fun pq : ℕ × ℕ => ({pq.1, pq.2} : Finset ℕ)) ↑P := by
    intro p hp q hq hpq; (have hp2lt := hlt_of_mem p hp); (have hq2lt := hlt_of_mem q hq); change ({p.1, p.2} : Finset ℕ) = {q.1, q.2} at hpq; (have hp1mem : p.1 ∈ ({q.1, q.2} : Finset ℕ) := by rw [← hpq]; simp); simp only [mem_insert, mem_singleton] at hp1mem; rcases hp1mem with h11 | h12
    · have hp2mem : p.2 ∈ ({q.1, q.2} : Finset ℕ) := by rw [← hpq]; simp
      simp only [mem_insert, mem_singleton] at hp2mem; rcases hp2mem with h21 | h22
      · exfalso; omega
      · exact Prod.ext h11 h22
    · have hq1mem : q.1 ∈ ({p.1, p.2} : Finset ℕ) := by rw [hpq]; simp
      simp only [mem_insert, mem_singleton] at hq1mem; rcases hq1mem with h21 | h22
      · omega
      · omega
  (have hcard := Finset.card_le_card_of_injOn (fun pq : ℕ × ℕ => ({pq.1, pq.2} : Finset ℕ)) hmap hinj); (have hpow : (T.powersetCard 2).card = T.card.choose 2 := Finset.card_powersetCard 2 T); rw [hpow] at hcard; (have hchoose : T.card.choose 2 ≤ 28 := by (have h := Nat.choose_le_choose 2 hTcard); (have h8 : (8 : ℕ).choose 2 = 28 := by decide); rwa [h8] at h); exact hcard.trans hchoose
private lemma exp_quarter_bound_k7q2 (L : ℝ) (hL : 1 ≤ L) :
    40 * L ^ 4 ≤ (10 : ℝ) ^ 12 * Real.exp (3 * L / 4) := by
  (have hL0 : 0 ≤ L := le_trans zero_le_one hL); (have hx0 : 0 ≤ 3 * L / 4 := by positivity); (have hpow := Real.pow_div_factorial_le_exp (3 * L / 4) hx0 8); (have hcoef : (40 : ℝ) ≤ (10 : ℝ) ^ 12 * ((3 / 4 : ℝ) ^ 8) / ((8 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]); (have hEq : (10 : ℝ) ^ 12 * ((3 * L / 4) ^ 8 / ((8 : ℕ).factorial : ℝ)) = ((10 : ℝ) ^ 12 * ((3 / 4 : ℝ) ^ 8) / ((8 : ℕ).factorial : ℝ)) * L ^ 8 := by rw [show (3 * L / 4 : ℝ) = (3 / 4) * L by ring, mul_pow]; norm_num [Nat.factorial]; ring); (have hL48 : L ^ 4 ≤ L ^ 8 := pow_le_pow_right₀ hL (by norm_num : 4 ≤ 8))
  calc 40 * L ^ 4 ≤ 40 * L ^ 8 := mul_le_mul_of_nonneg_left hL48 (by norm_num)
    _ ≤ ((10 : ℝ) ^ 12 * ((3 / 4 : ℝ) ^ 8) / ((8 : ℕ).factorial : ℝ)) * L ^ 8 :=
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg hL0 8)
    _ = (10 : ℝ) ^ 12 * ((3 * L / 4) ^ 8 / ((8 : ℕ).factorial : ℝ)) := hEq.symm
    _ ≤ (10 : ℝ) ^ 12 * Real.exp (3 * L / 4) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
private theorem rough_sieve1_k7q2 :
    ∃ C x1 : ℝ, 0 < C ∧ 2 ≤ x1 ∧
      ∀ x z : ℝ, x1 ≤ x → 2 < z → z ≤ x ^ (1 / 4 : ℝ) →
        (((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ =>
            ∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ))).card : ℝ) ≤
          C * x / Real.log z := by
  refine ⟨10 ^ 13, Real.exp 16, by positivity, ?_, ?_⟩
  · (have := Real.add_one_le_exp 16); linarith [Real.exp_pos 16]
  · intro x z hx hz2 hz4
    (have hx0 : 0 < x := by (have : 0 < Real.exp 16 := Real.exp_pos 16); linarith); (have hLx : 16 ≤ Real.log x := by (have h := Real.log_le_log (Real.exp_pos 16) hx); rwa [Real.log_exp] at h); (have hLx1 : 1 ≤ Real.log x := by linarith); (have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)); (have hlogz_le : Real.log z ≤ Real.log x / 4 := by (have h := Real.log_le_log (by linarith) hz4); rw [Real.log_rpow hx0] at h; linarith)
    set zc : ℝ := ((⌈z⌉₊ - 1 : ℕ) : ℝ) with hzc
    (have hzceil_le : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z); (have hzceil_lt : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)); (have hceil3 : 3 ≤ ⌈z⌉₊ := by by_contra h; (have hle2 : (⌈z⌉₊ : ℝ) ≤ 2 := by (have : ⌈z⌉₊ ≤ 2 := by omega); exact_mod_cast this); linarith); (have hzc_eq : zc = (⌈z⌉₊ : ℝ) - 1 := by rw [hzc]; (have h1 : 1 ≤ ⌈z⌉₊ := by omega); rw [Nat.cast_sub h1]; norm_num); (have hzc_ge2 : 2 ≤ zc := by rw [hzc_eq]; (have : (3 : ℝ) ≤ (⌈z⌉₊ : ℝ) := by exact_mod_cast hceil3); linarith); (have hzc_gt1 : 1 < zc := by linarith); (have hzc_lt_z : zc < z := by rw [hzc_eq]; linarith); (have hzc_le_z : zc ≤ z := by linarith); (have hzc_sq : z ≤ zc ^ 2 := by rw [hzc_eq]; (have hm3 : (3 : ℝ) ≤ (⌈z⌉₊ : ℝ) := by exact_mod_cast hceil3); (have hsq : (⌈z⌉₊ : ℝ) ≤ ((⌈z⌉₊ : ℝ) - 1) ^ 2 := by nlinarith [sq_nonneg ((⌈z⌉₊ : ℝ) - 3), hm3]); linarith); (have hlogzs_half : Real.log z / 2 ≤ Real.log zc := by (have hmono : Real.log z ≤ Real.log (zc ^ 2) := Real.log_le_log (by linarith) hzc_sq); rw [Real.log_pow] at hmono; norm_num at hmono; linarith)
    have hiff : ∀ p : ℕ, p.Prime → ((p : ℝ) ≤ zc ↔ (p : ℝ) < z) := by
      intro p hp; constructor
      · intro h; linarith
      · intro hlt; by_contra hnot; (have hlt_nat : ⌈z⌉₊ - 1 < p := by (have hltR : zc < (p : ℝ) := lt_of_not_ge hnot); rw [hzc_eq] at hltR; (have h1 : 1 ≤ ⌈z⌉₊ := by omega); (have h2 : ((⌈z⌉₊ - 1 : ℕ) : ℝ) < (p : ℝ) := by rw [Nat.cast_sub h1]; simpa using hltR); exact_mod_cast h2); (have hceil_le_p : ⌈z⌉₊ ≤ p := by omega); (have hceil_le_pR : (⌈z⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hceil_le_p); linarith
    have hfilt_eq : ((Icc ⌈x⌉₊ ⌊x + x⌋₊).filter (fun d : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ zc → ¬ p ∣ d)) = ((Icc ⌈x⌉₊ ⌊x + x⌋₊).filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → z ≤ (p : ℝ))) := by
      apply Finset.filter_congr; intro d hd; constructor
      · intro hs p hp hpd; by_contra hlt; (have hpz : (p : ℝ) < z := lt_of_not_ge hlt); exact hs p hp ((hiff p hp).mpr hpz) hpd
      · intro hr p hp hpz hpd; (have hlt : (p : ℝ) < z := (hiff p hp).mp hpz); (have := hr p hp hpd); linarith
    (have hsift := LeanLab.PNTSieve.BrunTitchmarsh.siftedSum_eq_card x x zc (by linarith)); (have hbound := LeanLab.PNTSieve.BrunTitchmarsh.siftedSum_le x x zc hx0 hx0 hzc_gt1); (have hfilter_card_eq : (((Icc ⌈x⌉₊ ⌊x + x⌋₊).filter (fun d : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ zc → ¬ p ∣ d)).card : ℝ) = BoundingSieve.siftedSum (s := (LeanLab.PNTSieve.BrunTitchmarsh.primeInterSieve x x zc (by linarith)).toBoundingSieve) := by rw [hsift])
    have hsubset : ((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ => ∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ))) ⊆ ((Icc ⌈x⌉₊ ⌊x + x⌋₊).filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → z ≤ (p : ℝ))) := by
      intro k hk; rw [mem_filter] at hk; obtain ⟨hkI, hkrough⟩ := hk; rw [mem_Ioc] at hkI; (have hceil_le : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le_floor_add_one x)
      have hkIcc : k ∈ Icc ⌈x⌉₊ ⌊x + x⌋₊ := by
        rw [mem_Icc]; constructor
        · omega
        · have h2 : (2 : ℝ) * x = x + x := by ring
          (have : ⌊2 * x⌋₊ = ⌊x + x⌋₊ := by rw [h2]); omega
      exact mem_filter.mpr ⟨hkIcc, hkrough⟩
    (have hcard_le : (((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ => ∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ))).card : ℝ) ≤ BoundingSieve.siftedSum (s := (LeanLab.PNTSieve.BrunTitchmarsh.primeInterSieve x x zc (by linarith)).toBoundingSieve) := by (have h1 : (((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ => ∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ))).card : ℝ) ≤ (((Icc ⌈x⌉₊ ⌊x + x⌋₊).filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → z ≤ (p : ℝ))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset); rw [← hfilt_eq] at h1; rwa [hfilter_card_eq] at h1); (have hlogzc_pos : 0 < Real.log zc := Real.log_pos hzc_gt1)
    have hterm1 : 2 * x / Real.log zc ≤ 4 * x / Real.log z := by
      (have hposhalf : 0 < Real.log z / 2 := by linarith); (have hinv : 1 / Real.log zc ≤ 1 / (Real.log z / 2) := one_div_le_one_div_of_le hposhalf hlogzs_half); (have hinv2 : 1 / (Real.log z / 2) = 2 / Real.log z := by field_simp)
      calc 2 * x / Real.log zc = (2 * x) * (1 / Real.log zc) := by ring
        _ ≤ (2 * x) * (2 / Real.log z) :=
            mul_le_mul_of_nonneg_left (hinv.trans_eq hinv2) (by positivity)
        _ = 4 * x / Real.log z := by ring
    have hterm2 : 5 * zc * (1 + Real.log zc) ^ 3 ≤ (10 : ℝ) ^ 12 * x / Real.log z := by
      (have hzc_le_root : zc ≤ x ^ (1 / 4 : ℝ) := hzc_le_z.trans hz4); (have hlogzc_nonneg : 0 ≤ Real.log zc := (Real.log_pos hzc_gt1).le); (have hlogzc_le : Real.log zc ≤ Real.log x / 4 := by (have h := Real.log_le_log (by linarith) hzc_le_root); rw [Real.log_rpow hx0] at h; linarith)
      have hzr_exp : zc ≤ Real.exp (Real.log x / 4) := by
        calc zc ≤ x ^ (1 / 4 : ℝ) := hzc_le_root
          _ = Real.exp (Real.log x / 4) := by
              rw [Real.rpow_def_of_pos hx0]
              congr 1; ring
      (have hlin : 1 + Real.log zc ≤ Real.log x := by (have hLx1 := hLx1); linarith); (have hcube : (1 + Real.log zc) ^ 3 ≤ (Real.log x) ^ 3 := pow_le_pow_left₀ (by linarith) hlin 3)
      have hval : 5 * zc * (1 + Real.log zc) ^ 3 ≤ 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 3 := by
        have h5 : 0 ≤ 5 * (1 + Real.log zc) ^ 3 := by positivity
        calc 5 * zc * (1 + Real.log zc) ^ 3 =
              (5 * (1 + Real.log zc) ^ 3) * zc := by ring
          _ ≤ (5 * (1 + Real.log zc) ^ 3) * Real.exp (Real.log x / 4) :=
              mul_le_mul_of_nonneg_left hzr_exp h5
          _ ≤ (5 * (Real.log x) ^ 3) * Real.exp (Real.log x / 4) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left hcube (by norm_num)
          _ = 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 3 := by ring
      have hexp : 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 3 ≤ (10 : ℝ) ^ 12 * x / Real.log x := by
        have hLpos : 0 < Real.log x := by linarith [hLx]
        have hmain : 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 3 ≤ (10 : ℝ) ^ 12 * Real.exp (Real.log x) / Real.log x := by
          rw [le_div_iff₀ hLpos]; (have hb := exp_quarter_bound_k7q2 (Real.log x) hLx1); (have hL4pos : 0 ≤ (Real.log x) ^ 4 := pow_nonneg hLpos.le 4)
          have hb5 : 5 * (Real.log x) ^ 4 ≤ (10 : ℝ) ^ 12 * Real.exp (3 * Real.log x / 4) := by
            calc 5 * (Real.log x) ^ 4 ≤ 40 * (Real.log x) ^ 4 := by
                  have := mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 40) hL4pos
                  linarith
              _ ≤ (10 : ℝ) ^ 12 * Real.exp (3 * Real.log x / 4) := hb
          (have hE : Real.exp (Real.log x) = Real.exp (Real.log x / 4) * Real.exp (3 * Real.log x / 4) := by rw [← Real.exp_add]; congr 1; ring); rw [hE]
          calc 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 3 * Real.log x
              = 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 4 := by ring
            _ ≤ Real.exp (Real.log x / 4) *
                  ((10 : ℝ) ^ 12 * Real.exp (3 * Real.log x / 4)) := by
                calc 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 4 =
                      Real.exp (Real.log x / 4) * (5 * (Real.log x) ^ 4) := by ring
                  _ ≤ Real.exp (Real.log x / 4) *
                        ((10 : ℝ) ^ 12 * Real.exp (3 * Real.log x / 4)) :=
                      mul_le_mul_of_nonneg_left hb5 (Real.exp_pos _).le
            _ = (10 : ℝ) ^ 12 * (Real.exp (Real.log x / 4) *
                  Real.exp (3 * Real.log x / 4)) := by ring
        calc 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 3
            ≤ (10 : ℝ) ^ 12 * Real.exp (Real.log x) / Real.log x := hmain
          _ = (10 : ℝ) ^ 12 * x / Real.log x := by rw [Real.exp_log hx0]
      (have hlogz_le_x : Real.log z ≤ Real.log x := by linarith); (have hlogx_le_logz : 1 / Real.log x ≤ 1 / Real.log z := one_div_le_one_div_of_le hlogz_pos hlogz_le_x)
      calc 5 * zc * (1 + Real.log zc) ^ 3
          ≤ 5 * Real.exp (Real.log x / 4) * (Real.log x) ^ 3 := hval
        _ ≤ (10 : ℝ) ^ 12 * x / Real.log x := hexp
        _ = ((10 : ℝ) ^ 12 * x) * (1 / Real.log x) := by ring
        _ ≤ ((10 : ℝ) ^ 12 * x) * (1 / Real.log z) :=
            mul_le_mul_of_nonneg_left hlogx_le_logz (by positivity)
        _ = (10 : ℝ) ^ 12 * x / Real.log z := by ring
    have htotal : BoundingSieve.siftedSum
        (s := (LeanLab.PNTSieve.BrunTitchmarsh.primeInterSieve x x zc (by linarith)).toBoundingSieve)
          ≤ 2 * x / Real.log zc + 5 * zc * (1 + Real.log zc) ^ 3 := hbound
    calc (((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ =>
            ∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ))).card : ℝ)
        ≤ BoundingSieve.siftedSum (s := (LeanLab.PNTSieve.BrunTitchmarsh.primeInterSieve x x zc (by linarith)).toBoundingSieve) := hcard_le
      _ ≤ 2 * x / Real.log zc + 5 * zc * (1 + Real.log zc) ^ 3 := htotal
      _ ≤ 4 * x / Real.log z + (10 : ℝ) ^ 12 * x / Real.log z := add_le_add hterm1 hterm2
      _ = ((4 + (10 : ℝ) ^ 12) * x) / Real.log z := by ring
      _ ≤ ((10 : ℝ) ^ 13) * x / Real.log z := by
          have hcoef : (4 + (10 : ℝ) ^ 12 : ℝ) ≤ (10 : ℝ) ^ 13 := by norm_num
          have hpos : 0 ≤ x / Real.log z := div_nonneg hx0.le hlogz_pos.le
          calc ((4 + (10 : ℝ) ^ 12) * x) / Real.log z =
                (4 + (10 : ℝ) ^ 12) * (x / Real.log z) := by ring
            _ ≤ ((10 : ℝ) ^ 13) * (x / Real.log z) :=
                mul_le_mul_of_nonneg_right hcoef hpos
            _ = ((10 : ℝ) ^ 13) * x / Real.log z := by ring
private lemma sum_image_fiber_k7q2 (N : ℕ) (F : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ k ∈ (range N).image F, (if Q k then (#{m ∈ range N | F m = k} : ℝ) else 0)) =
      (#{m ∈ range N | Q (F m)} : ℝ) := by
  rw [← Finset.sum_filter]; (have := Finset.sum_card_fiberwise_eq_card_filter (range N) (((range N).image F).filter Q) F); rw [← Nat.cast_sum, this]; congr 2; ext m; simp only [mem_filter, mem_range, mem_image]; constructor
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨m, h1, rfl⟩, h2⟩
private lemma root_filter_card_eq_k7q2 (d : ℕ) [NeZero d] (P : ZMod d → Prop)
    [DecidablePred P] :
    ((range d).filter (fun m : ℕ => P (m : ZMod d))).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun m _ => (m : ZMod d)) ?_ ?_ ?_
  · intro m hm; simp only [mem_filter, mem_range] at hm; exact mem_filter.mpr ⟨mem_univ _, by simpa using hm.2⟩
  · intro a ha b hb hab; simp only [mem_filter, mem_range] at ha hb; (have := congrArg ZMod.val hab); simpa [ZMod.val_cast_of_lt ha.1, ZMod.val_cast_of_lt hb.1] using this
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx; refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩; exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), by simpa using hx⟩
private lemma zmod_prime_roots_k7q2 (p : ℕ) [Fact p.Prime] [NeZero p] (n l : ℕ)
    (hcop : Nat.Coprime l n) :
    (Finset.univ.filter (fun x : ZMod p =>
      x * ((n : ZMod p) - (l : ZMod p) * x) = 0)).card =
      (if p ∣ l * n then 1 else 2) := by
  classical
  (have hp : p.Prime := Fact.out); (have hboth : ¬ (p ∣ l ∧ p ∣ n) := by rintro ⟨hl, hn⟩; (have h := Nat.dvd_gcd hl hn); rw [hcop.gcd_eq_one] at h; exact hp.not_dvd_one h); by_cases hpl : p ∣ l
  · have hn : ¬ p ∣ n := fun hn => hboth ⟨hpl, hn⟩
    rw [show (if p ∣ l * n then (1 : ℕ) else 2) = 1 by rw [ite_eq_left (dvd_mul_of_dvd_left hpl n)]]; (have hl0 : (l : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff l p).mpr hpl); (have hn0 : (n : ZMod p) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff n p).mp h))
    have hset : (Finset.univ.filter (fun x : ZMod p => x * ((n : ZMod p) - (l : ZMod p) * x) = 0)) = {0} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]; (have hx : x * ((n : ZMod p) - (l : ZMod p) * x) = x * (n : ZMod p) := by rw [hl0]; ring); rw [hx]; constructor
      · intro h; exact (mul_eq_zero.mp h).resolve_right hn0
      · intro h; rw [h]; ring
    rw [hset]; simp
  · by_cases hpn : p ∣ n
    · rw [show (if p ∣ l * n then (1 : ℕ) else 2) = 1 by rw [ite_eq_left (dvd_mul_of_dvd_right hpn l)]]
      (have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn); (have hl0 : (l : ZMod p) ≠ 0 := fun h => hpl ((ZMod.natCast_eq_zero_iff l p).mp h))
      have hset : (Finset.univ.filter (fun x : ZMod p => x * ((n : ZMod p) - (l : ZMod p) * x) = 0)) = {0} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]; (have hx : x * ((n : ZMod p) - (l : ZMod p) * x) = -((l : ZMod p) * x * x) := by rw [hn0]; ring); rw [hx]; constructor
        · intro h
          (have h1 : (l : ZMod p) * x * x = 0 := neg_eq_zero.mp h); rcases mul_eq_zero.mp h1 with hL | hX
          · exact (mul_eq_zero.mp hL).resolve_left hl0
          · exact hX
        · intro h; rw [h]; ring
      rw [hset]; simp
    · have hln : ¬ p ∣ l * n := by
        intro h; rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
        · exact hpl h'
        · exact hpn h'
      rw [show (if p ∣ l * n then (1 : ℕ) else 2) = 2 by rw [ite_eq_right hln]]; (have hl0 : (l : ZMod p) ≠ 0 := fun h => hpl ((ZMod.natCast_eq_zero_iff l p).mp h)); (have hn0 : (n : ZMod p) ≠ 0 := fun h => hpn ((ZMod.natCast_eq_zero_iff n p).mp h)); (let c : ZMod p := (n : ZMod p) * ((l : ZMod p)⁻¹)); (have hc0 : c ≠ 0 := mul_ne_zero hn0 (inv_ne_zero hl0))
      have hset : (Finset.univ.filter (fun x : ZMod p => x * ((n : ZMod p) - (l : ZMod p) * x) = 0)) = {0, c} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
        · intro hx
          rcases mul_eq_zero.mp hx with h | h
          · exact Or.inl h
          · right
            have hlin : (l : ZMod p) * x = (n : ZMod p) := (sub_eq_zero.mp h).symm
            calc x = ((l : ZMod p)⁻¹) * ((l : ZMod p) * x) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
              _ = ((l : ZMod p)⁻¹) * (n : ZMod p) := by rw [hlin]
              _ = c := by dsimp [c]; ring
        · rintro (rfl | rfl)
          · simp
          · have hlc : (l : ZMod p) * c = (n : ZMod p) := by
              dsimp [c]
              calc (l : ZMod p) * ((n : ZMod p) * (l : ZMod p)⁻¹) =
                    ((l : ZMod p) * (l : ZMod p)⁻¹) * (n : ZMod p) := by ring
                _ = (n : ZMod p) := by rw [mul_inv_cancel₀ hl0, one_mul]
            rw [hlc, sub_self, mul_zero]
      rw [hset, Finset.card_pair (Ne.symm hc0)]
private lemma zmod_roots_mul_k7q2 (a b : ℕ) [NeZero a] [NeZero b] [NeZero (a * b)]
    (hab : Nat.Coprime a b) (n l : ℕ) :
    (Finset.univ.filter (fun x : ZMod (a * b) =>
      x * ((n : ZMod (a * b)) - (l : ZMod (a * b)) * x) = 0)).card =
    (Finset.univ.filter (fun x : ZMod a =>
      x * ((n : ZMod a) - (l : ZMod a) * x) = 0)).card *
    (Finset.univ.filter (fun x : ZMod b =>
      x * ((n : ZMod b) - (l : ZMod b) * x) = 0)).card := by
  classical
  (let Pa : ZMod a → Prop := fun x => x * ((n : ZMod a) - (l : ZMod a) * x) = 0); (let Pb : ZMod b → Prop := fun x => x * ((n : ZMod b) - (l : ZMod b) * x) = 0); (let Pab : ZMod (a * b) → Prop := fun x => x * ((n : ZMod (a * b)) - (l : ZMod (a * b)) * x) = 0); (let e := ZMod.chineseRemainder hab)
  have hcongr : Fintype.card {x : ZMod (a * b) // Pab x} = Fintype.card ({x : ZMod a // Pa x} × {x : ZMod b // Pb x}) := by
    refine Fintype.card_congr ((e.toEquiv.subtypeEquiv ?_).trans (Equiv.subtypeProdEquivProd (p := Pa) (q := Pb))); intro x; (have hcastn : e (n : ZMod (a * b)) = ((n : ZMod a), (n : ZMod b)) := map_natCast e n); (have hcastl : e (l : ZMod (a * b)) = ((l : ZMod a), (l : ZMod b)) := map_natCast e l); (have hmap : e (x * ((n : ZMod (a * b)) - (l : ZMod (a * b)) * x)) = e x * (((n : ZMod a), (n : ZMod b)) - ((l : ZMod a), (l : ZMod b)) * e x) := by rw [map_mul, map_sub, map_mul, hcastn, hcastl]); constructor
    · intro hx; (have h0 : e (x * ((n : ZMod (a * b)) - (l : ZMod (a * b)) * x)) = 0 := by rw [hx, map_zero]); rw [hmap, Prod.ext_iff] at h0; exact ⟨by simpa [Pa] using h0.1, by simpa [Pb] using h0.2⟩
    · rintro ⟨h1, h2⟩; (have h0 : e (x * ((n : ZMod (a * b)) - (l : ZMod (a * b)) * x)) = 0 := by rw [hmap, Prod.ext_iff]; exact ⟨by simpa [Pa] using h1, by simpa [Pb] using h2⟩); exact (map_eq_zero_iff e e.injective).mp h0
  calc (Finset.univ.filter Pab).card
      = Fintype.card {x : ZMod (a * b) // Pab x} := (Fintype.card_subtype Pab).symm
    _ = Fintype.card ({x : ZMod a // Pa x} × {x : ZMod b // Pb x}) := hcongr
    _ = Fintype.card {x : ZMod a // Pa x} * Fintype.card {x : ZMod b // Pb x} :=
        Fintype.card_prod _ _
    _ = (Finset.univ.filter Pa).card * (Finset.univ.filter Pb).card := by
        rw [Fintype.card_subtype Pa, Fintype.card_subtype Pb]
private lemma zmod_roots_prod_card_k7q2 (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (n l : ℕ) (hcop : Nat.Coprime l n) :
    ((range (∏ p ∈ S, p)).filter (fun m : ℕ =>
      (m : ZMod (∏ p ∈ S, p)) *
        ((n : ZMod (∏ p ∈ S, p)) -
          (l : ZMod (∏ p ∈ S, p)) * (m : ZMod (∏ p ∈ S, p))) = 0)).card =
      ∏ p ∈ S, (if p ∣ l * n then 1 else 2) := by
  classical
  revert hS; refine Finset.induction_on S ?_ ?_
  · intro _
    have hset : (range (∏ p ∈ (∅ : Finset ℕ), p)).filter (fun m : ℕ => (m : ZMod (∏ p ∈ (∅ : Finset ℕ), p)) * ((n : ZMod (∏ p ∈ (∅ : Finset ℕ), p)) - (l : ZMod (∏ p ∈ (∅ : Finset ℕ), p)) * (m : ZMod (∏ p ∈ (∅ : Finset ℕ), p))) = 0) = {0} := by
      rw [Finset.prod_empty, Finset.range_one]; ext m; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
      · intro h; exact h.1
      · intro hm; subst hm; refine ⟨rfl, ?_⟩; ring
    rw [hset]; simp
  · intro p T hpT ih hS
    (have hp_prime := hS p (by simp)); (have hTprime : ∀ q ∈ T, q.Prime := fun q hq => hS q (by rw [Finset.mem_insert]; exact Or.inr hq))
    set D := ∏ q ∈ T, q with hD
    (have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hTprime q hq).ne_zero)); (have hcop_pD : Nat.Coprime p D := by apply Nat.Coprime.prod_right; intro q hq; exact (Nat.coprime_primes hp_prime (hTprime q hq)).mpr (fun heq => hpT (heq ▸ hq))); (have hprod : (∏ q ∈ insert p T, q) = p * D := by rw [Finset.prod_insert hpT, hD]); (haveI : Fact p.Prime := ⟨hp_prime⟩); (haveI : NeZero p := ⟨hp_prime.ne_zero⟩); (haveI : NeZero D := ⟨hD0⟩); (haveI : NeZero (p * D) := ⟨mul_ne_zero hp_prime.ne_zero hD0⟩); (have hih := ih hTprime); (have hbp := root_filter_card_eq_k7q2 p (fun x : ZMod p => x * ((n : ZMod p) - (l : ZMod p) * x) = 0)); (have hbD := root_filter_card_eq_k7q2 D (fun x : ZMod D => x * ((n : ZMod D) - (l : ZMod D) * x) = 0)); (have hbpD := root_filter_card_eq_k7q2 (p * D) (fun x : ZMod (p * D) => x * ((n : ZMod (p * D)) - (l : ZMod (p * D)) * x) = 0)); rw [hprod, Finset.prod_insert hpT]
    change ((range (p * D)).filter (fun m : ℕ =>
      (m : ZMod (p * D)) * ((n : ZMod (p * D)) -
        (l : ZMod (p * D)) * (m : ZMod (p * D))) = 0)).card =
      (if p ∣ l * n then 1 else 2) * ∏ q ∈ T, (if q ∣ l * n then 1 else 2)
    rw [hbpD, zmod_roots_mul_k7q2 p D hcop_pD n l, zmod_prime_roots_k7q2 p n l hcop, ← hbD, hih]
private lemma root_filter_card_le_two_pow_k7q2 (d : ℕ) (hd : Squarefree d) (hd0 : 0 < d)
    (n l : ℕ) (hcop : Nat.Coprime l n) :
    ((range d).filter (fun m : ℕ =>
      ((m : ZMod d) * ((n : ZMod d) - (l : ZMod d) * (m : ZMod d)) = 0))).card ≤
        2 ^ ArithmeticFunction.cardDistinctFactors d := by
  (haveI : NeZero d := ⟨hd0.ne'⟩); (have hdprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd); (have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp); (have hprod := zmod_roots_prod_card_k7q2 d.primeFactors hprime n l hcop); rw [hdprod] at hprod; rw [hprod]; (have hnodup := hd.nodup_primeFactorsList)
  have hcardω : ArithmeticFunction.cardDistinctFactors d = d.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply]
    calc d.primeFactorsList.dedup.length = d.primeFactorsList.length :=
          List.nodup_iff_length_dedup_eq.mp hnodup
      _ = d.primeFactorsList.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ = d.primeFactors.card := rfl
  rw [hcardω]; (have hle : ∀ p ∈ d.primeFactors, (if p ∣ l * n then (1 : ℕ) else 2) ≤ 2 := by intro p hp; split_ifs <;> omega)
  calc ∏ p ∈ d.primeFactors, (if p ∣ l * n then (1 : ℕ) else 2)
      ≤ ∏ _p ∈ d.primeFactors, (2 : ℕ) :=
        Finset.prod_le_prod hle
    _ = 2 ^ d.primeFactors.card := by rw [Finset.prod_const]
private lemma exp_seven_eighths_k7q2 (L : ℝ) (hL : 1 ≤ L) :
    64 * L ^ 8 ≤ (10 : ℝ) ^ 20 * Real.exp (7 * L / 8) := by
  (have hL0 : 0 ≤ L := le_trans zero_le_one hL); (have hx0 : 0 ≤ 7 * L / 8 := by positivity); (have hpow := Real.pow_div_factorial_le_exp (7 * L / 8) hx0 12); (have hcoef : (64 : ℝ) ≤ (10 : ℝ) ^ 20 * ((7 / 8 : ℝ) ^ 12) / ((12 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]); (have hEq : (10 : ℝ) ^ 20 * ((7 * L / 8) ^ 12 / ((12 : ℕ).factorial : ℝ)) = ((10 : ℝ) ^ 20 * ((7 / 8 : ℝ) ^ 12) / ((12 : ℕ).factorial : ℝ)) * L ^ 12 := by rw [show (7 * L / 8 : ℝ) = (7 / 8) * L by ring, mul_pow]; norm_num [Nat.factorial]; ring); (have hL812 : L ^ 8 ≤ L ^ 12 := pow_le_pow_right₀ hL (by norm_num : 8 ≤ 12))
  calc 64 * L ^ 8 ≤ 64 * L ^ 12 := mul_le_mul_of_nonneg_left hL812 (by norm_num)
    _ ≤ ((10 : ℝ) ^ 20 * ((7 / 8 : ℝ) ^ 12) / ((12 : ℕ).factorial : ℝ)) * L ^ 12 :=
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg hL0 12)
    _ = (10 : ℝ) ^ 20 * ((7 * L / 8) ^ 12 / ((12 : ℕ).factorial : ℝ)) := hEq.symm
    _ ≤ (10 : ℝ) ^ 20 * Real.exp (7 * L / 8) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
private theorem singProd_le_totient_k7q2 (n : ℕ) (hn : 0 < n) :
    LeanLab.SchnirelmannGoldbach.singProd n ≤ (n : ℝ) / (Nat.totient n : ℝ) := by
  rw [totient_ratio_k7q2 n hn]; unfold LeanLab.SchnirelmannGoldbach.singProd; apply Finset.prod_le_prod₀ (fun p hp => by positivity); intro p hp; (have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le); (have hp0 : 0 < (p : ℝ) := by linarith); (have hpm1 : 0 < (p : ℝ) - 1 := by linarith); (have h1 : (1 : ℝ) + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ) := by field_simp); rw [h1, div_le_div_iff₀ hp0 hpm1]; nlinarith
private lemma root_filter_card_eq_prod_k7q2 (d : ℕ) (hd : Squarefree d) (hd0 : 0 < d)
    (n l : ℕ) (hcop : Nat.Coprime l n) :
    ((range d).filter (fun m : ℕ =>
      ((m : ZMod d) * ((n : ZMod d) - (l : ZMod d) * (m : ZMod d)) = 0))).card =
      ∏ p ∈ d.primeFactors, (if p ∣ l * n then 1 else 2) := by
  (haveI : NeZero d := ⟨hd0.ne'⟩); (have hdprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd); (have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp); (have hprod := zmod_roots_prod_card_k7q2 d.primeFactors hprime n l hcop); rw [hdprod] at hprod; exact hprod
private theorem rough_sieve2_k7q2 :
    ∃ C X2 : ℝ, 0 < C ∧ 2 ≤ X2 ∧
      ∀ (X z : ℝ) (l n : ℕ), X2 ≤ X → 2 < z → z ≤ X ^ (1 / 8 : ℝ) →
        l.Prime → (l : ℝ) * X < (n : ℝ) → Nat.Coprime l n → Even n →
        (((Icc 1 ⌊X⌋₊).filter (fun k : ℕ =>
          (∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ)) ∧
          (∀ p : ℕ, p.Prime → p ∣ (n - l * k) → z ≤ (p : ℝ)))).card : ℝ) ≤
          C * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 := by
  refine ⟨10 ^ 22, Real.exp 8, by positivity, ?_, ?_⟩
  · (have := Real.add_one_le_exp 8); linarith [Real.exp_pos 8]
  · intro X z l n hX hz2 hz8 hp hlnX hcop hnEven
    (have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 8) hX); (have hX1 : 1 ≤ X := by (have := Real.add_one_le_exp 8); linarith); (have hLx8 : 8 ≤ Real.log X := by (have h := Real.log_le_log (Real.exp_pos 8) hX); rw [Real.log_exp] at h; exact h); (have hLx : 1 ≤ Real.log X := by linarith); (have hnpos : 0 < n := by (have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hp.pos); (have hprod_pos : 0 < (l : ℝ) * X := mul_pos hlpos hX0); (have hnR : (0 : ℝ) < (n : ℝ) := by linarith); exact_mod_cast hnR); (have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)); (have hlogz_le : Real.log z ≤ Real.log X / 8 := by (have h := Real.log_le_log (by linarith : (0 : ℝ) < z) hz8); rw [Real.log_rpow hX0] at h; linarith); (have hceil3 : 3 ≤ ⌈z⌉₊ := by by_contra h; (have hle2 : (⌈z⌉₊ : ℝ) ≤ 2 := by (have : ⌈z⌉₊ ≤ 2 := by omega); exact_mod_cast this); (have := Nat.le_ceil z); linarith); (let Dn : ℕ := ⌈z⌉₊ - 1); (let zc : ℝ := (Dn : ℝ)); (have hDn1 : 1 ≤ ⌈z⌉₊ := by omega); (have hzc_form : zc = (⌈z⌉₊ : ℝ) - 1 := by simp only [zc, Dn]; rw [Nat.cast_sub hDn1]; norm_num); (have hDn2 : 2 ≤ Dn := by omega); (have hzc_ge2 : 2 ≤ zc := by (have : (2 : ℝ) ≤ (Dn : ℝ) := by exact_mod_cast hDn2); simpa [zc] using this); (have hzc_gt1 : 1 < zc := by linarith); (have hzc_lt_z : zc < z := by rw [hzc_form]; linarith [Nat.ceil_lt_add_one (le_of_lt (by linarith : (0 : ℝ) < z))]); (have hzc_le_z : zc ≤ z := le_of_lt hzc_lt_z); (have hzc_sq : z ≤ zc ^ 2 := by rw [hzc_form]; (have hm3 : (3 : ℝ) ≤ (⌈z⌉₊ : ℝ) := by exact_mod_cast hceil3); (have hsq : (⌈z⌉₊ : ℝ) ≤ ((⌈z⌉₊ : ℝ) - 1) ^ 2 := by nlinarith [sq_nonneg ((⌈z⌉₊ : ℝ) - 3), hm3]); (have hzle := Nat.le_ceil z); linarith); (have hlogzs_half : Real.log z / 2 ≤ Real.log zc := by (have hmono : Real.log z ≤ Real.log (zc ^ 2) := Real.log_le_log (by linarith) hzc_sq); rw [Real.log_pow] at hmono; norm_num at hmono; linarith); (have hlogzc_pos : 0 < Real.log zc := Real.log_pos hzc_gt1)
    have hiff : ∀ p : ℕ, p.Prime → ((p : ℝ) ≤ zc ↔ (p : ℝ) < z) := by
      intro p hpp; constructor
      · intro h; linarith
      · intro hlt; by_contra hnot; (have hltR : zc < (p : ℝ) := lt_of_not_ge hnot); (have hltR' : (⌈z⌉₊ : ℝ) - 1 < (p : ℝ) := by linarith [hltR, hzc_form]); (have h2 : ((⌈z⌉₊ - 1 : ℕ) : ℝ) < (p : ℝ) := by rw [Nat.cast_sub hDn1]; simpa only [Nat.cast_one] using hltR'); (have hceille : ⌈z⌉₊ - 1 < p := by exact_mod_cast h2); (have hceil_le_p : ⌈z⌉₊ ≤ p := by omega); (have hceil_le_pR : (⌈z⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hceil_le_p); (have hzle : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z); linarith
    (let P : ℕ := primorial Dn); (let Nn : ℕ := ⌊X⌋₊ + 1); (let F : ℕ → ℕ := fun k => k * (n - l * k)); (have hP_sf : Squarefree P := LeanLab.PNTSieve.Sieve.primorial_squarefree Dn); (have hEvenln : Even (l * n) := by obtain ⟨r, hr⟩ := hnEven; exact ⟨l * r, by rw [hr]; ring⟩); (have hln0 : l * n ≠ 0 := mul_ne_zero hp.ne_zero (Nat.pos_iff_ne_zero.mp hnpos)); (have hzc_le1 : 1 ≤ zc := le_of_lt hzc_gt1)
    let s : SelbergSieve := {
      support := (range Nn).image F
      prodPrimes := P
      prodPrimes_squarefree := hP_sf
      weights := fun k => (#{m ∈ range Nn | F m = k} : ℝ)
      weights_nonneg := fun _ => Nat.cast_nonneg _
      totalMass := (Nn : ℝ)
      nu := LeanLab.SchnirelmannGoldbach.S1.nuN (l * n)
      nu_mult := (LeanLab.SchnirelmannGoldbach.S1.nuN_compMult (l * n)).isMultiplicative
      nu_pos_of_prime := fun p hpp _ => by
        rw [LeanLab.SchnirelmannGoldbach.S1.nuN_prime hpp]
        exact div_pos (LeanLab.SchnirelmannGoldbach.S1.wt_pos (l * n) p)
          (by exact_mod_cast hpp.pos)
      nu_lt_one_of_prime := fun p hpp _ =>
        LeanLab.SchnirelmannGoldbach.S1.nuN_lt_one hEvenln hpp
      level := zc
      one_le_level := hzc_le1 }
    have hsift_eq : BoundingSieve.siftedSum (s := s.toBoundingSieve) =
        (#({k ∈ range Nn | Nat.Coprime P (F k)}) : ℝ) := by
      change (∑ k ∈ (range Nn).image F,
        (if Nat.Coprime P k then (#{m ∈ range Nn | F m = k} : ℝ) else 0)) = _
      exact sum_image_fiber_k7q2 Nn F (fun k => Nat.Coprime P k)
    have hR_le : (((Icc 1 ⌊X⌋₊).filter (fun k : ℕ => (∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ)) ∧ (∀ p : ℕ, p.Prime → p ∣ (n - l * k) → z ≤ (p : ℝ)))).card : ℝ) ≤ BoundingSieve.siftedSum (s := s.toBoundingSieve) := by
      rw [hsift_eq]
      have hsub : ((Icc 1 ⌊X⌋₊).filter (fun k : ℕ => (∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ)) ∧ (∀ p : ℕ, p.Prime → p ∣ (n - l * k) → z ≤ (p : ℝ)))) ⊆ (range Nn).filter (fun k => Nat.Coprime P (F k)) := by
        intro k hk; obtain ⟨hkI, hk12⟩ := mem_filter.mp hk; obtain ⟨hk1, hk2⟩ := hk12; rw [mem_Icc] at hkI; apply mem_filter.mpr; constructor
        · rw [mem_range]; show k < ⌊X⌋₊ + 1; omega
        · by_contra hc
          obtain ⟨p, hpp, hpP, hpF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc; (have hpDn : p ≤ Dn := (LeanLab.PNTSieve.Sieve.prime_dvd_primorial_iff Dn p hpp).mp hpP); (have hpzc : (p : ℝ) ≤ zc := by (have : (p : ℝ) ≤ (Dn : ℝ) := by exact_mod_cast hpDn); simpa [zc] using this); (have hpzlt : (p : ℝ) < z := (hiff p hpp).mp hpzc); rcases (Nat.Prime.dvd_mul hpp).mp hpF with hpk | hpn
          · (have := hk1 p hpp hpk); linarith
          · (have := hk2 p hpp hpn); linarith
      exact_mod_cast Finset.card_le_card hsub
    (have hS_eq : LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s = LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum (LeanLab.SchnirelmannGoldbach.S1.gSieve (l * n) hEvenln zc hzc_le1) := by simp only [LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum, LeanLab.PNTSieve.SelbergSieve.selbergTerms, LeanLab.SchnirelmannGoldbach.S1.gSieve, s, P, zc, Dn, Nat.floor_natCast]); (have hbase := LeanLab.SchnirelmannGoldbach.S1.boundingSum_gSieve_ge (l * n) hEvenln hln0 zc hzc_le1); rw [← hS_eq] at hbase; (have hsing_pos : 0 < LeanLab.SchnirelmannGoldbach.singProd (l * n) := by unfold LeanLab.SchnirelmannGoldbach.singProd; apply Finset.prod_pos; intro p hpmem; (have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpmem).two_le); (have hp0 : 0 < (p : ℝ) := by linarith); (have : 0 < 1 / (p : ℝ) := by positivity); linarith)
    have hSpos : 0 < LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s := by
      have hdenpos : 0 < 32 * LeanLab.SchnirelmannGoldbach.singProd (l * n) := mul_pos (by norm_num) hsing_pos
      have hqpos : 0 < Real.log zc ^ 2 /
          (32 * LeanLab.SchnirelmannGoldbach.singProd (l * n)) :=
        div_pos (sq_pos_of_pos hlogzc_pos) hdenpos
      exact lt_of_lt_of_le hqpos hbase
    have hsing_ln : LeanLab.SchnirelmannGoldbach.singProd (l * n) ≤ 2 * ((n : ℝ) / (Nat.totient n : ℝ)) := by
      have hnot : l ∉ n.primeFactors := by intro hmem; (have hdvd : l ∣ n := (Nat.mem_primeFactors.mp hmem).2.1); (have hg := Nat.dvd_gcd dvd_rfl hdvd); rw [hcop.gcd_eq_one] at hg; exact hp.not_dvd_one hg
      have hpf : (l * n).primeFactors = insert l n.primeFactors := by
        ext p; rw [Nat.mem_primeFactors, Finset.mem_insert, Nat.mem_primeFactors]; constructor
        · rintro ⟨hpp, hpd, _⟩
          rcases (Nat.Prime.dvd_mul hpp).mp hpd with hpl | hpn
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpp hp).mp hpl)
          · exact Or.inr ⟨hpp, hpn, Nat.pos_iff_ne_zero.mp hnpos⟩
        · intro h
          rcases h with hpl | ⟨hpp, hpn, _⟩
          · rw [hpl]; exact ⟨hp, dvd_mul_right l n, mul_ne_zero hp.ne_zero (Nat.pos_iff_ne_zero.mp hnpos)⟩
          · exact ⟨hpp, dvd_mul_of_dvd_right hpn l, mul_ne_zero hp.ne_zero (Nat.pos_iff_ne_zero.mp hnpos)⟩
      (have hfac : (1 : ℝ) + 1 / (l : ℝ) ≤ 2 := by (have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp.two_le); (have hl0 : 0 < (l : ℝ) := by linarith); (have hdiv : (1 : ℝ) / (l : ℝ) ≤ 1 := by rw [div_le_one hl0]; linarith); linarith); unfold LeanLab.SchnirelmannGoldbach.singProd; rw [hpf, Finset.prod_insert hnot]
      calc (1 + 1 / (l : ℝ)) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))
          ≤ 2 * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hfac
              (Finset.prod_nonneg (fun p hp => by positivity))
        _ ≤ 2 * ((n : ℝ) / (Nat.totient n : ℝ)) :=
            mul_le_mul_of_nonneg_left (singProd_le_totient_k7q2 n hnpos) (by norm_num)
    have hmain_bound : (Nn : ℝ) / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤ 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 := by
      (have hinv : 1 / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤ 32 * LeanLab.SchnirelmannGoldbach.singProd (l * n) / Real.log zc ^ 2 := by rw [div_le_div_iff₀ hSpos (sq_pos_of_pos hlogzc_pos)]; (have hdenpos : 0 < 32 * LeanLab.SchnirelmannGoldbach.singProd (l * n) := mul_pos (by norm_num) hsing_pos); (have := (div_le_iff₀ hdenpos).mp hbase); simpa [mul_comm, mul_left_comm, mul_assoc] using this); (have hNn_le : (Nn : ℝ) ≤ 2 * X := by (have hfloor := Nat.floor_le hX0.le); (have hNn : (Nn : ℝ) = (⌊X⌋₊ : ℝ) + 1 := by simp [Nn]); rw [hNn]; linarith); (have hratio_nonneg : 0 ≤ (n : ℝ) / (Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr hnpos).le)
      have hnum_le : (Nn : ℝ) * (32 * LeanLab.SchnirelmannGoldbach.singProd (l * n)) ≤ (2 * X) * (32 * (2 * ((n : ℝ) / (Nat.totient n : ℝ)))) := by
        have hprod := mul_le_mul hNn_le hsing_ln (le_of_lt hsing_pos) (by linarith)
        calc (Nn : ℝ) * (32 * LeanLab.SchnirelmannGoldbach.singProd (l * n)) =
              32 * ((Nn : ℝ) * LeanLab.SchnirelmannGoldbach.singProd (l * n)) := by ring
          _ ≤ 32 * ((2 * X) * (2 * ((n : ℝ) / (Nat.totient n : ℝ)))) :=
              mul_le_mul_of_nonneg_left hprod (by norm_num)
          _ = (2 * X) * (32 * (2 * ((n : ℝ) / (Nat.totient n : ℝ)))) := by ring
      have hstep : (Nn : ℝ) / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤ (Nn : ℝ) * (32 * LeanLab.SchnirelmannGoldbach.singProd (l * n)) / Real.log zc ^ 2 := by
        calc (Nn : ℝ) / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s =
              (Nn : ℝ) * (1 / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s) := by ring
          _ ≤ (Nn : ℝ) * (32 * LeanLab.SchnirelmannGoldbach.singProd (l * n) /
                Real.log zc ^ 2) :=
              mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
          _ = (Nn : ℝ) * (32 * LeanLab.SchnirelmannGoldbach.singProd (l * n)) /
                Real.log zc ^ 2 := by ring
      have hstep2 : (Nn : ℝ) * (32 * LeanLab.SchnirelmannGoldbach.singProd (l * n)) /
            Real.log zc ^ 2 ≤
          (2 * X) * (32 * (2 * ((n : ℝ) / (Nat.totient n : ℝ)))) / Real.log zc ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      have hstep3 : (2 * X) * (32 * (2 * ((n : ℝ) / (Nat.totient n : ℝ)))) / Real.log zc ^ 2 ≤ 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 := by
        (have hcoef1 : (2 * X) * (32 * (2 * ((n : ℝ) / (Nat.totient n : ℝ)))) = 128 * X * ((n : ℝ) / (Nat.totient n : ℝ)) := by ring); rw [hcoef1]; (have hlog_sq_le : Real.log z ^ 2 ≤ 4 * Real.log zc ^ 2 := by (have hhalf := hlogzs_half); nlinarith [hlogz_pos, hlogzc_pos]); (have hlog2_pos : 0 < Real.log z ^ 2 := sq_pos_of_pos hlogz_pos); (have hlogc2_pos : 0 < Real.log zc ^ 2 := sq_pos_of_pos hlogzc_pos); (have hnum_nonneg : 0 ≤ 128 * X * ((n : ℝ) / (Nat.totient n : ℝ)) := by positivity)
        calc 128 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log zc ^ 2
            ≤ 128 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 * 4 := by
              have hinvlog : 1 / Real.log zc ^ 2 ≤ 4 / Real.log z ^ 2 := by
                rw [div_le_div_iff₀ hlogc2_pos hlog2_pos]
                linarith
              calc 128 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log zc ^ 2 =
                    (128 * X * ((n : ℝ) / (Nat.totient n : ℝ))) * (1 / Real.log zc ^ 2) := by ring
                _ ≤ (128 * X * ((n : ℝ) / (Nat.totient n : ℝ))) * (4 / Real.log z ^ 2) :=
                    mul_le_mul_of_nonneg_left hinvlog hnum_nonneg
                _ = 128 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 * 4 := by ring
          _ = 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 := by ring
      exact hstep.trans (hstep2.trans hstep3)
    (have hsift_bound := LeanLab.PNTSieve.SelbergSieve.selberg_bound_simple s); (have hS_ne : LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≠ 0 := ne_of_gt hSpos); (have hP_ne : P ≠ 0 := hP_sf.ne_zero)
    have hrem_le : ∀ d ∈ P.divisors, |BoundingSieve.rem (s := s.toBoundingSieve) d| ≤ 2 ^ ArithmeticFunction.cardDistinctFactors d := by
      intro d hdmem; rw [Nat.mem_divisors] at hdmem; obtain ⟨hdP, _⟩ := hdmem; (have hd_sf : Squarefree d := Squarefree.squarefree_of_dvd hdP hP_sf); (have hd0 : 0 < d := Nat.pos_of_ne_zero hd_sf.ne_zero)
      have hdmul : BoundingSieve.multSum (s := s.toBoundingSieve) d =
          (#({m ∈ range Nn | d ∣ F m}) : ℝ) := by
        change (∑ k ∈ (range Nn).image F,
          if d ∣ k then (#{m ∈ range Nn | F m = k} : ℝ) else 0) = _
        exact sum_image_fiber_k7q2 Nn F (fun k => d ∣ k)
      have hrem_eq : BoundingSieve.rem (s := s.toBoundingSieve) d =
          (#({m ∈ range Nn | d ∣ F m}) : ℝ) -
            (∏ p ∈ d.primeFactors,
              LeanLab.SchnirelmannGoldbach.S1.wt (l * n) p) / (d : ℝ) * (Nn : ℝ) := by
        rw [BoundingSieve.rem, hdmul]
        congr 1
        simp only [s, LeanLab.SchnirelmannGoldbach.S1.nuN_apply,
          LeanLab.SchnirelmannGoldbach.S1.rhoN_squarefree hd_sf]
      (let Qd : ℕ → Prop := fun m : ℕ => ((m : ZMod d) * ((n : ZMod d) - (l : ZMod d) * (m : ZMod d)) = 0)); (have hper : Function.Periodic Qd d := by intro m; simp only [Qd]; push_cast; rw [ZMod.natCast_self, add_zero]); (have hQiff : ∀ m ∈ range Nn, (d ∣ F m ↔ Qd m) := by intro m hm; (have hk : m ≤ ⌊X⌋₊ := by (have hmr := mem_range.mp hm); (have : Nn = ⌊X⌋₊ + 1 := rfl); omega); (have hmX : (m : ℝ) ≤ X := by (have h1 : (m : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hk); (have h2 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le); linarith); (have hlm_lt : l * m < n := by (have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hp.pos); (have h1 : (l : ℝ) * (m : ℝ) ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_left hmX hlpos.le); (have h2 : (l : ℝ) * (m : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 hlnX); (have h2' : ((l * m : ℕ) : ℝ) < (n : ℝ) := by push_cast; exact h2); exact_mod_cast h2'); (have hFcast : (F m : ZMod d) = (m : ZMod d) * ((n : ZMod d) - (l : ZMod d) * (m : ZMod d)) := by (have hsub : ((n - l * m : ℕ) : ZMod d) = (n : ZMod d) - (l : ZMod d) * (m : ZMod d) := by rw [Nat.cast_sub (le_of_lt hlm_lt)]; push_cast; ring); simp only [F]; rw [Nat.cast_mul, hsub]); rw [← ZMod.natCast_eq_zero_iff (F m) d]; change (F m : ZMod d) = 0 ↔ Qd m; rw [hFcast])
      have hNn_eq : (#({m ∈ range Nn | d ∣ F m}) : ℝ) = (#({m ∈ range Nn | Qd m}) : ℝ) := by
        congr 2; ext m; simp only [mem_filter]; constructor
        · rintro ⟨hm, hdiv⟩; exact ⟨hm, (hQiff m hm).mp hdiv⟩
        · rintro ⟨hm, hq⟩; exact ⟨hm, (hQiff m hm).mpr hq⟩
      have hdroot_eq : (#({m ∈ range d | Qd m}) : ℝ) = (∏ p ∈ d.primeFactors, LeanLab.SchnirelmannGoldbach.S1.wt (l * n) p) := by (have hroot := root_filter_card_eq_prod_k7q2 d hd_sf hd0 n l hcop); change (#((range d).filter (fun m : ℕ => ((m : ZMod d) * ((n : ZMod d) - (l : ZMod d) * (m : ZMod d)) = 0))) : ℝ) = _; rw [hroot]; rw [Nat.cast_prod]; apply Finset.prod_congr rfl; intro p hp; by_cases h : p ∣ l * n <;> simp [LeanLab.SchnirelmannGoldbach.S1.wt, h]
      have hdroot_le : (#({m ∈ range d | Qd m}) : ℝ) ≤ 2 ^ ArithmeticFunction.cardDistinctFactors d := by
        (have h := root_filter_card_le_two_pow_k7q2 d hd_sf hd0 n l hcop); (have h' : ((range d).filter (fun m : ℕ => ((m : ZMod d) * ((n : ZMod d) - (l : ZMod d) * (m : ZMod d)) = 0))).card ≤ 2 ^ ArithmeticFunction.cardDistinctFactors d := h)
        have hcast : (#({m ∈ range d | Qd m}) : ℕ) =
            ((range d).filter (fun m : ℕ =>
              ((m : ZMod d) * ((n : ZMod d) - (l : ZMod d) * (m : ZMod d)) = 0))).card := rfl
        rw [hcast]; exact_mod_cast h'
      have hper_bound := LeanLab.SchnirelmannGoldbach.S1.count_periodic_approx Qd hd0 hper Nn
      have hrem_abs : |BoundingSieve.rem (s := s.toBoundingSieve) d| ≤
          (#({m ∈ range d | Qd m}) : ℝ) := by
        rw [hrem_eq, hNn_eq, ← hdroot_eq]
        have heq : (#({m ∈ range Nn | Qd m}) : ℝ) - (#({m ∈ range d | Qd m}) : ℝ) / (d : ℝ) * (Nn : ℝ) = (#({m ∈ range Nn | Qd m}) : ℝ) - (#({m ∈ range d | Qd m}) : ℝ) * (Nn : ℝ) / (d : ℝ) := by ring
        rw [heq]
        exact hper_bound
      exact hrem_abs.trans hdroot_le
    have herr_sum : (∑ d ∈ P.divisors, if (d : ℝ) ≤ zc then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0) ≤ zc * (1 + Real.log zc) ^ 6 := by
      calc (∑ d ∈ P.divisors,
            if (d : ℝ) ≤ zc then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
              |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)
          ≤ ∑ d ∈ P.divisors,
            if (d : ℝ) ≤ zc then ((6 : ℕ) : ℝ) ^
              ArithmeticFunction.cardDistinctFactors d else 0 := by
            apply Finset.sum_le_sum
            intro d hd
            split_ifs with hle
            · have h1 := hrem_le d hd
              have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := by
                positivity
              have h2 := mul_le_mul_of_nonneg_left h1 h3pos
              calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
                    |BoundingSieve.rem (s := s.toBoundingSieve) d|
                  ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
                    (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := h2
                _ = ((6 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := by
                    rw [← mul_pow]
                    norm_num
            · rfl
        _ ≤ zc * (1 + Real.log zc) ^ 6 := by
            have h := LeanLab.PNTSieve.Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow
              (P := P) (h := 6) zc hzc_le1 hP_sf
            simpa using h
    have herr_bound : zc * (1 + Real.log zc) ^ 6 ≤ (10 : ℝ) ^ 20 * X / Real.log z ^ 2 := by
      (have hzc_le_root : zc ≤ X ^ (1 / 8 : ℝ) := hzc_le_z.trans hz8); (have hlogzc_le : Real.log zc ≤ Real.log X / 8 := by (have h := Real.log_le_log (by linarith) hzc_le_root); rw [Real.log_rpow hX0] at h; linarith)
      have hzc_exp : zc ≤ Real.exp (Real.log X / 8) := by
        calc zc ≤ X ^ (1 / 8 : ℝ) := hzc_le_root
          _ = Real.exp (Real.log X / 8) := by
              rw [Real.rpow_def_of_pos hX0]
              congr 1
              ring
      (have hlin : 1 + Real.log zc ≤ Real.log X := by linarith [hLx8, hlogzc_le]); (have hcube : (1 + Real.log zc) ^ 6 ≤ (Real.log X) ^ 6 := pow_le_pow_left₀ (by linarith) hlin 6)
      have hprod_le : zc * (1 + Real.log zc) ^ 6 ≤ Real.exp (Real.log X / 8) * (Real.log X) ^ 6 := by
        have hright0 : 0 ≤ (1 + Real.log zc) ^ 6 := by positivity
        calc zc * (1 + Real.log zc) ^ 6
            ≤ Real.exp (Real.log X / 8) * (1 + Real.log zc) ^ 6 :=
              mul_le_mul_of_nonneg_right hzc_exp hright0
          _ ≤ Real.exp (Real.log X / 8) * (Real.log X) ^ 6 :=
              mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le
      have hLpos : 0 < Real.log X := Real.log_pos (by (have : 1 < X := by linarith [Real.add_one_le_exp 8, hX]); exact this)
      have htarget : Real.exp (Real.log X / 8) * (Real.log X) ^ 6 ≤ (10 : ℝ) ^ 20 * Real.exp (Real.log X) / (Real.log X) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hLpos)]; (have hb := exp_seven_eighths_k7q2 (Real.log X) hLx); (have hL8 : (Real.log X) ^ 6 * (Real.log X) ^ 2 = (Real.log X) ^ 8 := by ring); (have heL : Real.exp (Real.log X) = Real.exp (Real.log X / 8) * Real.exp (7 * Real.log X / 8) := by rw [← Real.exp_add]; congr 1; ring); rw [heL]
        calc Real.exp (Real.log X / 8) * (Real.log X) ^ 6 * (Real.log X) ^ 2
            = Real.exp (Real.log X / 8) * (Real.log X) ^ 8 := by
                rw [← hL8]; ring
          _ ≤ Real.exp (Real.log X / 8) *
                ((10 : ℝ) ^ 20 * Real.exp (7 * Real.log X / 8)) := by
              have hnonneg : 0 ≤ (Real.log X) ^ 8 := by positivity
              have h1 : (Real.log X) ^ 8 ≤ 64 * (Real.log X) ^ 8 := by
                have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 64) hnonneg
                linarith
              exact mul_le_mul_of_nonneg_left (h1.trans hb) (Real.exp_pos _).le
          _ = (10 : ℝ) ^ 20 * (Real.exp (Real.log X / 8) *
                Real.exp (7 * Real.log X / 8)) := by ring
      (have htargetX : Real.exp (Real.log X / 8) * (Real.log X) ^ 6 ≤ (10 : ℝ) ^ 20 * X / (Real.log X) ^ 2 := by (have hXlog : Real.exp (Real.log X) = X := Real.exp_log hX0); rwa [hXlog] at htarget); (have hlogz_le_L : Real.log z ≤ Real.log X := by linarith); (have hsq_le : Real.log z ^ 2 ≤ (Real.log X) ^ 2 := by (have hLX : 0 ≤ Real.log X := by linarith [hLx8]); exact (sq_le_sq₀ hlogz_pos.le hLX).mpr hlogz_le_L)
      have hdiv_ge : (10 : ℝ) ^ 20 * X / (Real.log X) ^ 2 ≤
          (10 : ℝ) ^ 20 * X / Real.log z ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogz_pos) hsq_le
      exact hprod_le.trans (htargetX.trans hdiv_ge)
    have htotal_err : BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤
        (Nn : ℝ) / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s +
          ∑ d ∈ P.divisors,
            if (d : ℝ) ≤ zc then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
              |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0 := by
      simpa [s, P, zc, Nn] using hsift_bound
    (have hratio_ge1 : 1 ≤ (n : ℝ) / (Nat.totient n : ℝ) := by (have hle : (Nat.totient n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n); (have hpos : 0 < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hnpos); rw [le_div_iff₀ hpos]; linarith); (have hratio_nonneg : 0 ≤ (n : ℝ) / (Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr hnpos).le)
    calc (((Icc 1 ⌊X⌋₊).filter (fun k : ℕ =>
          (∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ)) ∧
          (∀ p : ℕ, p.Prime → p ∣ (n - l * k) → z ≤ (p : ℝ)))).card : ℝ)
        ≤ BoundingSieve.siftedSum (s := s.toBoundingSieve) := hR_le
      _ ≤ (Nn : ℝ) / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s +
            ∑ d ∈ P.divisors,
              if (d : ℝ) ≤ zc then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
                |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0 := htotal_err
      _ ≤ 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 +
            (10 : ℝ) ^ 20 * X / Real.log z ^ 2 :=
          add_le_add hmain_bound (herr_sum.trans herr_bound)
      _ ≤ (10 : ℝ) ^ 22 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 := by
          have hlog2pos : 0 < Real.log z ^ 2 := sq_pos_of_pos hlogz_pos
          have hnum : 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) + (10 : ℝ) ^ 20 * X ≤ (10 : ℝ) ^ 22 * X * ((n : ℝ) / (Nat.totient n : ℝ)) := by
            have hX0le : 0 ≤ X := hX0.le
            have h1 : (10 : ℝ) ^ 20 * X ≤ (10 : ℝ) ^ 20 * X * ((n : ℝ) / (Nat.totient n : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hratio_ge1
                (by positivity : 0 ≤ (10 : ℝ) ^ 20 * X)
              simpa [mul_assoc] using this
            have h2 : 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) ≤ (10 : ℝ) ^ 20 * X * ((n : ℝ) / (Nat.totient n : ℝ)) := by
              have hposprod : 0 ≤ X * ((n : ℝ) / (Nat.totient n : ℝ)) := by positivity
              calc 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) =
                    512 * (X * ((n : ℝ) / (Nat.totient n : ℝ))) := by ring
                _ ≤ (10 : ℝ) ^ 20 * (X * ((n : ℝ) / (Nat.totient n : ℝ))) :=
                    mul_le_mul_of_nonneg_right (by norm_num) hposprod
                _ = (10 : ℝ) ^ 20 * X * ((n : ℝ) / (Nat.totient n : ℝ)) := by ring
            have h3 : (2 : ℝ) * ((10 : ℝ) ^ 20) ≤ (10 : ℝ) ^ 22 := by norm_num
            have hsum : (10 : ℝ) ^ 20 * X * ((n : ℝ) / (Nat.totient n : ℝ)) + (10 : ℝ) ^ 20 * X * ((n : ℝ) / (Nat.totient n : ℝ)) = (2 * (10 : ℝ) ^ 20) * (X * ((n : ℝ) / (Nat.totient n : ℝ))) := by ring
            calc 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) + (10 : ℝ) ^ 20 * X
                ≤ (10 : ℝ) ^ 20 * X * ((n : ℝ) / (Nat.totient n : ℝ)) +
                  (10 : ℝ) ^ 20 * X * ((n : ℝ) / (Nat.totient n : ℝ)) :=
                  add_le_add h2 h1
              _ = (2 * (10 : ℝ) ^ 20) * (X * ((n : ℝ) / (Nat.totient n : ℝ))) := by ring
              _ ≤ (10 : ℝ) ^ 22 * (X * ((n : ℝ) / (Nat.totient n : ℝ))) :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = (10 : ℝ) ^ 22 * X * ((n : ℝ) / (Nat.totient n : ℝ)) := by ring
          have heq : 512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) / Real.log z ^ 2 + (10 : ℝ) ^ 20 * X / Real.log z ^ 2 = (512 * X * ((n : ℝ) / (Nat.totient n : ℝ)) + (10 : ℝ) ^ 20 * X) / Real.log z ^ 2 := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right hnum hlog2pos.le
private lemma lowLayers_eq_indicator_k7q2 (s : Finset ℕ) (n : ℕ) (z Z : ℝ)
    (hz1 : 1 < z) (hzZ : z ≤ Z)
    (hpos : ∀ a ∈ s, 0 < a)
    (hcop : ∀ a ∈ s, ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ n) :
    Sieve565.lowLayers s n z Z =
      ∑ a ∈ s, (if z ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < Z then (1 : ℝ) else 0) := by
  unfold Sieve565.lowLayers
  have hcard : ∀ r, ((Sieve565.layer s n r).card : ℝ) = ∑ a ∈ s, if a ∈ Sieve565.layer s n r then (1 : ℝ) else 0 := by
    intro r
    have hfilt : s.filter (fun a => a ∈ Sieve565.layer s n r) = Sieve565.layer s n r := by
      ext a; rw [mem_filter]; constructor
      · intro h; exact h.2
      · intro h; exact ⟨(mem_filter.mp (mem_filter.mp h).1).1, h⟩
    rw [Finset.sum_boole, hfilt]
  simp_rw [hcard]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a ha; by_cases hane1 : a = 1
  · subst a; (have hmin1 : Nat.minFac 1 = 1 := Nat.minFac_eq_one_iff.mpr rfl); rw [hmin1, if_neg (by intro h; simp only [Nat.cast_one] at h; linarith [h.1])]; rw [Finset.sum_boole]; (have hempty : (Sieve565.cutPrimes s n z Z).filter (fun r => (1 : ℕ) ∈ Sieve565.layer s n r) = ∅ := by rw [Finset.filter_eq_empty_iff]; intro r hr hlay; obtain ⟨h1, hdiv⟩ := mem_filter.mp hlay; obtain ⟨_, hrp, _⟩ := mem_filter.mp hr; (have hr1 : r = 1 := Nat.eq_one_of_dvd_one hdiv); subst r; exact absurd hrp.two_le (by omega)); rw [hempty]; simp
  · have ha0 : 0 < a := hpos a ha
    (have hqprime : (a.minFac).Prime := Nat.minFac_prime hane1); (have hqdvd : a.minFac ∣ a := Nat.minFac_dvd a); (have hqnotn : ¬ a.minFac ∣ n := hcop a ha a.minFac hqprime hqdvd); (have hq_le_sup : a.minFac ≤ s.sup id := by (have h1 : a ≤ s.sup id := le_sup (f := id) ha); (have h2 : a.minFac ≤ a := Nat.le_of_dvd ha0 hqdvd); omega)
    have hsieved_iff : ∀ r, r.Prime → r ∣ a → (a ∈ Sieve565.layer s n r ↔ (∀ p : ℕ, p.Prime → (p : ℝ) < (r : ℝ) → p ∣ a → p ∣ n)) := by
      intro r hrp hra; constructor
      · intro hlay p hp hplt hpa; (have hsieved := (mem_filter.mp (mem_filter.mp hlay).1).2); by_contra hpn; exact hsieved p hp hplt hpn hpa
      · intro h; refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha, ?_⟩, hra⟩; intro p hp hplt hpn hpa; exact hpn (h p hp hplt hpa)
    by_cases hcond : z ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < Z
    · have hfilter : (Sieve565.cutPrimes s n z Z).filter (fun r => a ∈ Sieve565.layer s n r) = {a.minFac} := by
        ext r; rw [mem_filter, mem_singleton]; constructor
        · rintro ⟨hr, hlay⟩; obtain ⟨hrange, hrp, hzr, hrZ, hrn⟩ := mem_filter.mp hr; obtain ⟨haS, hra⟩ := mem_filter.mp hlay; (have hsieved := (mem_filter.mp haS).2); (have hr2 : 2 ≤ r := hrp.two_le); (have hqr : a.minFac ≤ r := Nat.minFac_le_of_dvd hr2 hra); (have hnotlt : ¬ (a.minFac : ℝ) < (r : ℝ) := by intro hlt; exact hsieved a.minFac hqprime hlt hqnotn hqdvd); (have hle : r ≤ a.minFac := by (have : (r : ℝ) ≤ (a.minFac : ℝ) := le_of_not_gt hnotlt); exact_mod_cast this); omega
        · intro h
          subst r; refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
          · exact ⟨hqprime, hcond.1, hcond.2, hqnotn⟩
          · rw [hsieved_iff a.minFac hqprime hqdvd]; intro p hp hplt hpa; (have hqp : a.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpa); (have : (a.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp); linarith
      rw [Finset.sum_boole, hfilter]; simp [hcond]
    · have hfilter : (Sieve565.cutPrimes s n z Z).filter (fun r => a ∈ Sieve565.layer s n r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro r hr hlay; obtain ⟨hrange, hrp, hzr, hrZ, hrn⟩ := mem_filter.mp hr; obtain ⟨haS, hra⟩ := mem_filter.mp hlay; (have hsieved := (mem_filter.mp haS).2); (have hqr : a.minFac ≤ r := Nat.minFac_le_of_dvd hrp.two_le hra); by_cases hzq : z ≤ (a.minFac : ℝ)
        · have hltZ : (a.minFac : ℝ) < Z := by (have : (a.minFac : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr); linarith
          exact hcond ⟨hzq, hltZ⟩
        · (have hqltz : (a.minFac : ℝ) < z := lt_of_not_ge hzq); (have hq_lt_r : (a.minFac : ℝ) < (r : ℝ) := lt_of_lt_of_le hqltz hzr); exact hsieved a.minFac hqprime hq_lt_r hqnotn hqdvd
      rw [Finset.sum_boole, hfilter]; simp [hcond]
private lemma window_threshold_k7q2 (ε : ℝ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000) :
    ∃ T : ℝ, ∀ N : ℝ, T ≤ N →
      2 ≤ N ∧ 2 * localization N ε + windowLength N ε ≤ N ∧
        1 < localization N ε ∧ 16 ≤ Real.log N ∧
        windowLength N ε ≤ localization N ε := by
  refine ⟨Real.exp 16, fun N hN => ?_⟩; (have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 16) hN); (have hN1 : 1 < N := by (have := Real.add_one_le_exp 16); (have := Real.exp_pos 16); linarith); (have hlog : 16 ≤ Real.log N := by (have h := Real.log_le_log (Real.exp_pos 16) hN); rwa [Real.log_exp] at h); (have hY1 : 1 < localization N ε := by unfold localization; exact Real.one_lt_rpow hN1 (by linarith)); (have hYN : localization N ε ≤ N ^ (3 / 4 : ℝ) := by unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hAN : windowLength N ε ≤ N ^ (1 / 4 : ℝ) := by unfold windowLength; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hNsplit : N = N ^ (1 / 4 : ℝ) * N ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num); (have hupos : 0 < N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _); (have hu3 : 3 ≤ N ^ (1 / 4 : ℝ) := by (have h4 : Real.exp 4 ≤ N ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hNpos]; apply Real.exp_le_exp.mpr; linarith); (have hexp4 : 3 ≤ Real.exp 4 := by (have := Real.add_one_le_exp 4); (have := Real.exp_pos 4); linarith); linarith); (have hb_eq : N ^ (3 / 4 : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 3 := by rw [← Real.rpow_natCast (N ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hNpos.le]; congr 1; norm_num)
  have hpoly : 2 * N ^ (3 / 4 : ℝ) + N ^ (1 / 4 : ℝ) ≤ N := by
    set a : ℝ := N ^ (1 / 4 : ℝ) with ha
    (have ha3 : 3 ≤ a := hu3); (have ha0 : 0 < a := hupos); (have hmul : 1 ≤ a ^ 2 * (a - 2) := by (have h1 : (9 : ℝ) ≤ a ^ 2 := by nlinarith); (have h2 : (1 : ℝ) ≤ a - 2 := by linarith); nlinarith [h1, h2, mul_nonneg (show 0 ≤ a ^ 2 by positivity) (show 0 ≤ a - 2 by linarith)]); (have hcube : a ^ 3 * (a - 2) = a * (a ^ 2 * (a - 2)) := by ring)
    have hgoal : 2 * a ^ 3 + a ≤ a * a ^ 3 := by
      have h : a ≤ a ^ 3 * (a - 2) := by
        have h0 : a ≤ a * (a ^ 2 * (a - 2)) := by
          calc a = a * 1 := by ring
            _ ≤ a * (a ^ 2 * (a - 2)) := mul_le_mul_of_nonneg_left hmul ha0.le
        rwa [show a * (a ^ 2 * (a - 2)) = a ^ 3 * (a - 2) by ring] at h0
      have h4 : 2 * a ^ 3 + a ≤ a ^ 4 := by nlinarith [h]
      calc 2 * a ^ 3 + a ≤ a ^ 4 := h4
        _ = a * a ^ 3 := by ring
    have hNsplit' : N = a * a ^ 3 := by rw [hNsplit, hb_eq]
    calc 2 * N ^ (3 / 4 : ℝ) + N ^ (1 / 4 : ℝ)
        = 2 * a ^ 3 + a := by rw [hb_eq, ← ha]
      _ ≤ a * a ^ 3 := hgoal
      _ = N := hNsplit'.symm
  (have h2 : (2 : ℝ) ≤ N := by (have := Real.add_one_le_exp 16); (have := Real.exp_pos 16); linarith); (have hY_lower : N ^ (1 / 4 : ℝ) ≤ localization N ε := by unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); exact ⟨h2, by linarith, hY1, hlog, le_trans hAN hY_lower⟩
private lemma pairDomain_eq_star_k7q2 (Y : ℝ) (n : ℕ)
    (hn : ⌊Real.sqrt (2 * Y)⌋₊ ≤ n) :
    pairDomain true Y n = pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊ := by
  have key : ∀ pq : ℕ × ℕ, (pq.1 : ℝ) ≤ Real.sqrt (2 * Y) → (pq.2 : ℝ) < min (pq.1 : ℝ) (Real.sqrt (2 * Y / (pq.1 : ℝ))) → pq.1 ≤ ⌊Real.sqrt (2 * Y)⌋₊ ∧ pq.2 ≤ ⌊Real.sqrt (2 * Y)⌋₊ := by
    intro pq h1 h2; constructor
    · exact Nat.le_floor h1
    · exact Nat.le_floor ((le_of_lt (lt_of_lt_of_le h2 (min_le_left _ _))).trans h1)
  ext pq; simp only [pairDomain, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_filter, Finset.mem_range]; constructor
  · rintro ⟨hb, h⟩; exact ⟨⟨Nat.lt_succ_of_le (key pq h.2.2.1 h.2.2.2.2.2.1).1, Nat.lt_succ_of_le (key pq h.2.2.1 h.2.2.2.2.2.1).2⟩, h⟩
  · rintro ⟨hb, h⟩; exact ⟨⟨Nat.lt_succ_of_le ((key pq h.2.2.1 h.2.2.2.2.2.1).1.trans hn), Nat.lt_succ_of_le ((key pq h.2.2.1 h.2.2.2.2.2.1).2.trans hn)⟩, h⟩
private theorem layer_rewrite_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) :
    ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε, ∀ model : Bool,
      pairRemoved model true N (localization N ε) n ((localization N ε) ^ delta ε)
          ((localization N ε) ^ (16 / 135 : ℝ)) =
        ∑ a ∈ sourceSet model N (localization N ε) n 1,
          (if (localization N ε) ^ delta ε ≤ (a.minFac : ℝ) ∧
              (a.minFac : ℝ) < (localization N ε) ^ (16 / 135 : ℝ)
            then (((pairDomain true (localization N ε)
                ⌊Real.sqrt (2 * localization N ε)⌋₊).filter
                  (fun pq => pq.1 * pq.2 ∣ a)).card : ℝ)
            else 0) := by
  (have hεsmall : ε ≤ 1 / 1000 := by (have hcube : (16 / 135 : ℝ) ^ 3 / 8 ≤ 1 / 1000 := by norm_num); linarith); (have hsm3 : ε ≤ (16 / 135 : ℝ) ^ 3 := by (have hc : (16 / 135 : ℝ) ^ 3 / 8 ≤ (16 / 135 : ℝ) ^ 3 := by (have : (0 : ℝ) ≤ (16 / 135 : ℝ) ^ 3 := by positivity); linarith); linarith); obtain ⟨T, hT⟩ := window_threshold_k7q2 ε hε hεsmall; refine ⟨T, fun N hN n hn model => ?_⟩; obtain ⟨hN2, hsmallN, hY1, hlogN⟩ := hT N hN
  set Y : ℝ := localization N ε with hY
  set A : ℝ := windowLength N ε with hA
  unfold window at hn; obtain ⟨hnIoc, hnEven⟩ := mem_filter.mp hn; obtain ⟨hfloorN_lt, hn_le_floor⟩ := mem_Ioc.mp hnIoc; (have hNpos : 0 < N := by linarith); (have hN_lt_n : N < (n : ℝ) := by (have h1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N); (have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by (have : ⌊N⌋₊ + 1 ≤ n := by omega); exact_mod_cast this); linarith); (have hAnonneg : 0 ≤ A := by rw [hA]; unfold windowLength; exact (Real.rpow_pos_of_pos hNpos _).le); (have hn_le : (n : ℝ) ≤ N + A := by (have h1 : (n : ℝ) ≤ (⌊N + A⌋₊ : ℝ) := by exact_mod_cast hn_le_floor); (have h2 : (⌊N + A⌋₊ : ℝ) ≤ N + A := Nat.floor_le (by linarith)); linarith); (have hYpos : 0 < Y := by rw [hY]; unfold localization; exact Real.rpow_pos_of_pos (by linarith) _); (have hApos : 0 < A := by rw [hA]; unfold windowLength; exact Real.rpow_pos_of_pos (by linarith) _); (have hYpos' : 0 < localization N ε := by rwa [← hY]); (have hYexp_pos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hz1 : 1 < Y ^ delta ε := Real.one_lt_rpow hY1 hYexp_pos); (have hzZ : Y ^ delta ε ≤ Y ^ (16 / 135 : ℝ) := by apply Real.rpow_le_rpow_of_exponent_le hY1.le; (have := Source565.delta_cutoff ε hε hsm3); unfold delta at this; exact this); (have hsqrt_le_n : ⌊Real.sqrt (2 * Y)⌋₊ ≤ n := by (have h2Y_lt_N2 : 2 * Y < N ^ 2 := by (have h2YltN : 2 * Y < N := by linarith); nlinarith [hN2, h2YltN, hYpos]); (have hsqrt_lt : Real.sqrt (2 * Y) < N := by rw [Real.sqrt_lt' (by linarith)]; exact h2Y_lt_N2); (have hfloor_le : (⌊Real.sqrt (2 * Y)⌋₊ : ℝ) ≤ Real.sqrt (2 * Y) := Nat.floor_le (Real.sqrt_nonneg _)); (have : (⌊Real.sqrt (2 * Y)⌋₊ : ℝ) < (n : ℝ) := by linarith); exact_mod_cast (le_of_lt this))
  have hcop_pq : ∀ pq ∈ pairDomain true Y n, ∀ a ∈ sourceSet model N Y n (pq.1 * pq.2), ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ (if model then 1 else n) := by
    intro pq hpq a ha p hp hpa; cases model with
    | true =>
      simp only [if_true]
      intro hp1
      have hp_eq1 : p = 1 := Nat.eq_one_of_dvd_one hp1
      have := hp.two_le
      omega
    | false =>
      simp only [Bool.false_eq_true, if_false] at ha ⊢
      intro hpn
      unfold sourceSet at ha
      simp only [Bool.false_eq_true, if_false, mem_filter] at ha
      obtain ⟨haIcc, hdvd, hnaP, hlow, hhigh⟩ := ha
      have ha_le_n : a ≤ n := (mem_Icc.mp haIcc).2
      have ha_pos : 0 < a := by have := (mem_Icc.mp haIcc).1; omega
      have hna_eq : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub ha_le_n
      have ha_lt : (a : ℝ) < A + Y := by
        have h1 : N - Y < ((n - a : ℕ) : ℝ) := hlow
        rw [hna_eq] at h1
        linarith
      have hp_dvd_na : p ∣ n - a := Nat.dvd_sub hpn hpa
      have hcases := (Nat.dvd_prime hnaP).mp hp_dvd_na
      rcases hcases with hp1 | hpeq
      · have := hp.two_le; omega
      · have hp_le_a : p ≤ a := Nat.le_of_dvd ha_pos hpa
        have hp_le_aR : (p : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp_le_a
        have hp_eq_naR : (p : ℝ) = ((n - a : ℕ) : ℝ) := by exact_mod_cast hpeq
        rw [hna_eq] at hp_eq_naR
        linarith
  (have hstep : ∀ pq ∈ pairDomain true Y n, Sieve565.lowLayers (sourceSet model N Y n (pq.1 * pq.2)) (if model then 1 else n) (Y ^ delta ε) (Y ^ (16 / 135 : ℝ)) = ∑ a ∈ sourceSet model N Y n (pq.1 * pq.2), (if Y ^ delta ε ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < Y ^ (16 / 135 : ℝ) then (1 : ℝ) else 0) := by intro pq hpq; exact lowLayers_eq_indicator_k7q2 _ _ _ _ hz1 hzZ (fun a ha => (sourceSet_bounds model N Y n (pq.1 * pq.2) a ha).1) (hcop_pq pq hpq)); (let S0 : Finset ℕ := sourceSet model N Y n 1); (let f : ℕ → ℝ := fun a => if Y ^ delta ε ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < Y ^ (16 / 135 : ℝ) then (1 : ℝ) else 0); (have hsource_eq : ∀ d : ℕ, sourceSet model N Y n d = S0.filter (fun a => d ∣ a) := by intro d; ext a; simp only [S0, sourceSet, mem_filter, one_dvd, true_and, and_assoc]; tauto); (have hsum_d : ∀ d : ℕ, ∑ a ∈ sourceSet model N Y n d, f a = ∑ a ∈ S0, if d ∣ a then f a else 0 := by intro d; rw [hsource_eq d, Finset.sum_filter]); (have hfirst : (∑ pq ∈ pairDomain true Y n, Sieve565.lowLayers (sourceSet model N Y n (pq.1 * pq.2)) (if model then 1 else n) (localization N ε ^ delta ε) (localization N ε ^ (16 / 135 : ℝ))) = ∑ pq ∈ pairDomain true Y n, ∑ a ∈ S0, if pq.1 * pq.2 ∣ a then f a else 0 := by apply Finset.sum_congr rfl; intro pq hpq; rw [hstep pq hpq]; exact hsum_d (pq.1 * pq.2)); unfold pairRemoved; rw [hfirst]; rw [Finset.sum_comm]
  have hinner : ∀ (D : Finset (ℕ × ℕ)) (a : ℕ), ∑ pq ∈ D, (if pq.1 * pq.2 ∣ a then f a else 0) = f a * ((D.filter (fun pq => pq.1 * pq.2 ∣ a)).card : ℝ) := by
    intro D a
    calc ∑ pq ∈ D, (if pq.1 * pq.2 ∣ a then f a else 0)
        = ∑ pq ∈ D, f a * (if pq.1 * pq.2 ∣ a then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro pq hpq; split_ifs <;> ring
      _ = f a * ∑ pq ∈ D, (if pq.1 * pq.2 ∣ a then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
      _ = f a * ((D.filter (fun pq => pq.1 * pq.2 ∣ a)).card : ℝ) := by
            rw [Finset.sum_boole]
  trans ∑ a ∈ S0, f a * (((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ a)).card : ℝ)
  · apply Finset.sum_congr rfl; intro a ha; rw [hinner (pairDomain true Y n) a, pairDomain_eq_star_k7q2 Y n hsqrt_le_n]
  · dsimp only [S0, f]
    apply Finset.sum_congr rfl; intro a ha; by_cases hc : Y ^ delta ε ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < Y ^ (16 / 135 : ℝ)
    · simp [hc]
    · simp [hc]
private lemma block_cover_k7q2 (L0 U : ℝ) (hL0 : 0 < L0) (hLU : L0 ≤ U)
    (Mb : ℕ → ℝ) (hMb : ∀ b, Mb b = min ((2:ℝ)^b * L0) U) :
    (∀ b m : ℕ, Mb b < (m:ℝ) → (m:ℝ) ≤ 2 * Mb b →
        (∀ b' < b, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) →
        L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U ∧ (2:ℝ)^b * L0 < 2 * U) ∧
    (∀ m : ℕ, L0 < (m:ℝ) → (m:ℝ) ≤ 2 * U →
        ∃ b : ℕ, Mb b < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b ∧
          (∀ b' < b, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) ∧
          ∀ b2 : ℕ, Mb b2 < (m:ℝ) → (m:ℝ) ≤ 2 * Mb b2 →
            (∀ b' < b2, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) → b2 = b) := by
  have hMb_ge : ∀ b, L0 ≤ Mb b := by
    intro b; rw [hMb b]; (have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num))
    have hmul : L0 ≤ (2 : ℝ) ^ b * L0 := by
      calc L0 = 1 * L0 := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ b * L0 := mul_le_mul_of_nonneg_right h2 hL0.le
    exact le_min hmul hLU
  have hMb_le : ∀ b, Mb b ≤ U := by intro b; rw [hMb b]; exact min_le_right _ _
  have hstep : ∀ d m : ℕ, Mb (d + 1) < (m:ℝ) → (m:ℝ) ≤ 2 * Mb (d + 1) → ¬(Mb d < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb d) → (2:ℝ)^d * L0 < U := by
    intro d m hlt hle hnot; by_contra h; (have hge : U ≤ (2:ℝ)^d * L0 := le_of_not_gt h); (have hMd : Mb d = U := by rw [hMb d]; exact min_eq_right hge); (have hMd1 : Mb (d + 1) = U := by rw [hMb (d + 1)]; apply min_eq_right; (have hpow : (2:ℝ)^(d+1) * L0 = 2 * ((2:ℝ)^d * L0) := by rw [pow_succ']; ring); rw [hpow]; linarith); apply hnot; constructor
    · rw [hMd, ← hMd1]; exact hlt
    · rw [hMd, ← hMd1]; exact hle
  constructor
  · intro b m hlt hle hfirst
    (have hLm : L0 < (m:ℝ) := lt_of_le_of_lt (hMb_ge b) hlt); (have hmU : (m:ℝ) ≤ 2 * U := le_trans hle (mul_le_mul_of_nonneg_left (hMb_le b) (by norm_num))); refine ⟨hLm, hmU, ?_⟩; cases b with
    | zero =>
      have : (2:ℝ)^0 * L0 = L0 := by norm_num
      rw [this]; linarith
    | succ d =>
      have hdltU := hstep d m hlt hle (hfirst d (Nat.lt_succ_self d))
      have hpow : (2:ℝ)^(d+1) * L0 = 2 * ((2:ℝ)^d * L0) := by
        rw [pow_succ']; ring
      rw [hpow]; linarith
  · intro m hm0 hmU
    have hPex : ∃ b : ℕ, (m:ℝ) ≤ 2 * Mb b := by obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (U / L0) (by norm_num : (1:ℝ) < 2); refine ⟨b, ?_⟩; (have hpowL : U < (2:ℝ)^b * L0 := by (have := mul_lt_mul_of_pos_right hb hL0); rwa [div_mul_cancel₀ U hL0.ne'] at this); (have hMbU : Mb b = U := by rw [hMb b]; exact min_eq_right (le_of_lt hpowL)); rw [hMbU]; linarith
    set b : ℕ := Nat.find hPex with hbdef
    (have hb_spec : (m:ℝ) ≤ 2 * Mb b := by rw [hbdef]; exact Nat.find_spec hPex); (have hb_min : ∀ b' < b, ¬(m:ℝ) ≤ 2 * Mb b' := by intro b' hb'; (have hlt : b' < Nat.find hPex := by rwa [← hbdef]); exact Nat.find_min hPex hlt)
    have hb_lt : Mb b < (m:ℝ) := by
      rcases Nat.eq_zero_or_pos b with hb0 | hbpos
      · rw [hb0]; (have h0 : Mb 0 = L0 := by rw [hMb 0]; (have hpow0 : (2:ℝ)^0 * L0 = L0 := by norm_num); rw [hpow0, min_eq_left hLU]); rw [h0]; exact hm0
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, b = d + 1 := ⟨b - 1, by omega⟩; (have hdlt : d < b := by omega); (have hnot : ¬(m:ℝ) ≤ 2 * Mb d := hb_min d hdlt); (have hltmd : 2 * Mb d < (m:ℝ) := lt_of_not_ge hnot); (have hdltU : (2:ℝ)^d * L0 < U := by by_contra h; (have hge : U ≤ (2:ℝ)^d * L0 := le_of_not_gt h); (have hMd : Mb d = U := by rw [hMb d]; exact min_eq_right hge); rw [hMd] at hltmd; linarith); (have hd_eq : Mb d = (2:ℝ)^d * L0 := by (have h := hMb d); rw [min_eq_left (le_of_lt hdltU)] at h; exact h); (have hpow : (2:ℝ)^(d+1) * L0 = 2 * ((2:ℝ)^d * L0) := by rw [pow_succ']; ring); rw [hd, hMb (d+1)]; apply lt_of_le_of_lt (min_le_left _ _); rw [hpow]; rw [hd_eq] at hltmd; linarith
    refine ⟨b, hb_lt, hb_spec, ?_, ?_⟩
    · intro b' hb' hmem; exact hb_min b' hb' hmem.2
    · intro b2 hlt2 hle2 hfirst2
      (have hfirstb : ∀ b' < b, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b') := fun b' hb' hmem => hb_min b' hb' hmem.2); rcases lt_trichotomy b2 b with h | h | h
      · exact absurd ⟨hlt2, hle2⟩ (hfirstb b2 h)
      · exact h
      · exact absurd ⟨hb_lt, hb_spec⟩ (hfirst2 b h)
private lemma block_index_bound_k7q2 (ε N Y : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8)
    (hY : Y = localization N ε) (hN2 : 2 ≤ N) (hlogN : 1000 ≤ Real.log N)
    (b : ℕ) (hb : (2:ℝ)^b * Y^(119 / 135 : ℝ) < 2 * Y^(1 - delta ε)) :
    28 * (b + 1) ≤ ⌈(4:ℝ) * Real.log N⌉₊ := by
  (have hεsmall : ε ≤ 1 / 1000 := by (have hcube : (16 / 135 : ℝ) ^ 3 / 8 ≤ 1 / 1000 := by norm_num); linarith); (have hsm3 : ε ≤ (16 / 135 : ℝ) ^ 3 := by (have hc : (16 / 135 : ℝ) ^ 3 / 8 ≤ (16 / 135 : ℝ) ^ 3 := by (have : (0 : ℝ) ≤ (16 / 135 : ℝ) ^ 3 := by positivity); linarith); linarith); (have hNpos : 0 < N := by linarith); (have hN1 : 1 < N := by linarith); (have hYpos : 0 < Y := by rw [hY]; unfold localization; exact Real.rpow_pos_of_pos hNpos _); (have hY1 : 1 < Y := by rw [hY]; unfold localization; exact Real.one_lt_rpow hN1 (by linarith)); (have hlogYpos : 0 < Real.log Y := Real.log_pos hY1); (have hlogNnonneg : 0 ≤ Real.log N := by linarith); (have hlogY_le : Real.log Y ≤ (3 / 4) * Real.log N := by rw [hY]; unfold localization; rw [Real.log_rpow hNpos]; (have hcoeff : 7 / 12 + ε ≤ 3 / 4 := by linarith); nlinarith); (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hsm : delta ε ≤ 16 / 135 := Source565.delta_cutoff ε hε hsm3); (have hL0pos : 0 < (2:ℝ)^b * Y^(119 / 135 : ℝ) := by positivity); (have hRpos : 0 < 2 * Y^(1 - delta ε) := by apply mul_pos (by norm_num); exact Real.rpow_pos_of_pos hYpos _); (have hloglt := Real.log_lt_log hL0pos hb); (have hlogL : Real.log ((2:ℝ)^b * Y^(119 / 135 : ℝ)) = (b:ℝ) * Real.log 2 + (119 / 135 : ℝ) * Real.log Y := by rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hYpos _)), Real.log_pow, Real.log_rpow hYpos]); (have hlogR : Real.log (2 * Y^(1 - delta ε)) = Real.log 2 + (1 - delta ε) * Real.log Y := by rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hYpos _)), Real.log_rpow hYpos]); rw [hlogL, hlogR] at hloglt
  have hkey : (b:ℝ) * Real.log 2 < Real.log 2 + (16 / 135 : ℝ) * Real.log Y := by
    have hcoef : (1 - delta ε) - (119 / 135 : ℝ) ≤ 16 / 135 := by linarith [hδpos]
    have hle : ((1 - delta ε) - (119 / 135 : ℝ)) * Real.log Y ≤
        (16 / 135 : ℝ) * Real.log Y :=
      mul_le_mul_of_nonneg_right hcoef hlogYpos.le
    (have hdiff : ((1 - delta ε) - (119 / 135 : ℝ)) * Real.log Y = (1 - delta ε) * Real.log Y - (119 / 135 : ℝ) * Real.log Y := by ring); linarith
  (have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]); (have hlog2_lt : Real.log 2 < (1 : ℝ) := by linarith [Real.log_two_lt_d9]); (have hkey2 : (b:ℝ) * (69 / 100) < 1 + (4 / 45) * Real.log N := by (have h2 : (b:ℝ) * (69 / 100) ≤ (b:ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg b)); (have h3 : Real.log 2 + (16 / 135 : ℝ) * Real.log Y ≤ 1 + (4 / 45) * Real.log N := by nlinarith [hlog2_lt, hlogY_le]); linarith); (have hbnd : (b:ℝ) ≤ (100 / 69) * (1 + (4 / 45) * Real.log N) := by nlinarith [hkey2]); (have htarget : 28 * ((b:ℝ) + 1) ≤ 4 * Real.log N := by nlinarith [hbnd, hlogN]); (have hceil := Nat.le_ceil ((4:ℝ) * Real.log N)); (have hcast : ((28 * (b + 1) : ℕ) : ℝ) ≤ (⌈(4:ℝ) * Real.log N⌉₊ : ℝ) := by push_cast; linarith); exact_mod_cast hcast
private lemma wt_sum_eq_vCore_k7q2 (ε N Y L0 U : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8)
    (hY : Y = localization N ε) (hN2 : 2 ≤ N) (hlogN : 1000 ≤ Real.log N)
    (hL0def : L0 = Y ^ (119 / 135 : ℝ)) (hUdef : U = Y ^ (1 - delta ε))
    (Mb : ℕ → ℝ) (hMb : ∀ b, Mb b = min ((2:ℝ)^b * L0) U)
    (vC : ℕ → ℝ) (hv0 : ∀ m, 0 ≤ vC m) (hv28 : ∀ m, vC m ≤ 28)
    (hvsupp : ∀ m : ℕ, ¬(L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U) → vC m = 0)
    (m : ℕ) :
    (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
      (if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧
          ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b'))
       then min 1 (vC m / 28) else 0)) = vC m := by
  (have hsm3 : ε ≤ (16 / 135 : ℝ) ^ 3 := by (have hc : (16 / 135 : ℝ) ^ 3 / 8 ≤ (16 / 135 : ℝ) ^ 3 := by (have : (0 : ℝ) ≤ (16 / 135 : ℝ) ^ 3 := by positivity); linarith); linarith); (have hNpos : 0 < N := by linarith); (have hN1 : 1 < N := by linarith); (have hYpos : 0 < Y := by rw [hY]; unfold localization; exact Real.rpow_pos_of_pos hNpos _); (have hY1 : 1 < Y := by rw [hY]; unfold localization; exact Real.one_lt_rpow hN1 (by linarith)); (have hL0pos : 0 < L0 := by rw [hL0def]; exact Real.rpow_pos_of_pos hYpos _); (have hUpos : 0 < U := by rw [hUdef]; exact Real.rpow_pos_of_pos hYpos _); (have hLU : L0 ≤ U := by rw [hL0def, hUdef]; apply Real.rpow_le_rpow_of_exponent_le hY1.le; (have hsm := Source565.delta_cutoff ε hε hsm3); linarith); (have hbc := block_cover_k7q2 L0 U hL0pos hLU Mb hMb)
  have hmb_ge : ∀ b, L0 ≤ Mb b := by
    intro b; rw [hMb b]; (have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num))
    have hmul : L0 ≤ (2 : ℝ) ^ b * L0 := by
      calc L0 = 1 * L0 := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ b * L0 := mul_le_mul_of_nonneg_right h2 hL0pos.le
    exact le_min hmul hLU
  (have hmb_le : ∀ b, Mb b ≤ U := by intro b; rw [hMb b]; exact min_le_right _ _); (let c : ℝ := min 1 (vC m / 28)); by_cases hIn : L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
  · obtain ⟨b, hb_lt, hb_le, hb_first, hb_uniq⟩ := hbc.2 m hIn.1 hIn.2
    (have hbbound_raw := (hbc.1 b m hb_lt hb_le (fun b' hb' hmem => hb_first b' hb' hmem)).2.2); (have hbbound : 28 * (b + 1) ≤ ⌈(4:ℝ) * Real.log N⌉₊ := by apply block_index_bound_k7q2 ε N Y hε hε0 hY hN2 hlogN b; rw [← hL0def, ← hUdef]; exact hbbound_raw)
    have hpred : ∀ j : ℕ, (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) ↔ j / 28 = b := by
      intro j; constructor
      · rintro ⟨hlt, hle, hfirst⟩; exact hb_uniq (j / 28) hlt hle hfirst
      · intro hj; rw [hj]; exact ⟨hb_lt, hb_le, hb_first⟩
    have hsum1 : (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, (if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) then c else 0)) = ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, (if j / 28 = b then c else 0) := by
      apply Finset.sum_congr rfl; intro j hj; by_cases hp : (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b'))
      · (have hjb : j / 28 = b := (hpred j).mp hp); rw [if_pos hp, if_pos hjb]
      · (have hjb : ¬ j / 28 = b := fun h => hp ((hpred j).mpr h)); rw [if_neg hp, if_neg hjb]
    have hfilter_eq : (range ⌈(4:ℝ) * Real.log N⌉₊).filter (fun j => j / 28 = b) = Finset.Ico (28 * b) (28 * b + 28) := by
      ext j; rw [mem_filter, mem_range, mem_Ico]; constructor
      · intro ⟨hjrange, hjdiv⟩; (have hd := (Nat.div_eq_iff (k := 28) (x := j) (y := b) (by norm_num)).mp hjdiv); constructor <;> omega
      · intro ⟨hlo, hhi⟩
        constructor
        · have hle : 28 * b + 28 ≤ ⌈(4:ℝ) * Real.log N⌉₊ := by omega
          omega
        · exact (Nat.div_eq_iff (k := 28) (x := j) (y := b) (by norm_num)).mpr ⟨by omega, by omega⟩
    have hsum2 : (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, (if j / 28 = b then c else 0)) = 28 * c := by
      calc (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
            (if j / 28 = b then c else 0))
          = c * ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
              (if j / 28 = b then (1:ℝ) else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj; split_ifs <;> ring
        _ = c * (((range ⌈(4:ℝ) * Real.log N⌉₊).filter (fun j => j / 28 = b)).card : ℝ) := by
              rw [Finset.sum_boole]
        _ = c * ((Finset.Ico (28 * b) (28 * b + 28)).card : ℝ) := by rw [hfilter_eq]
        _ = 28 * c := by
              have hcard : (Finset.Ico (28 * b) (28 * b + 28)).card = 28 := by
                rw [Nat.card_Ico]; omega
              rw [hcard]; norm_num; ring
    rw [hsum1, hsum2]; dsimp only [c]; (have hvc_nonneg : 0 ≤ vC m := hv0 m); (have hvc_le : vC m ≤ 28 := hv28 m); (have hmin : min (1:ℝ) (vC m / 28) = vC m / 28 := by apply min_eq_right; rw [div_le_one (by norm_num : (0:ℝ) < 28)]; exact hvc_le); rw [hmin]; field_simp
  · have hvc0 : vC m = 0 := hvsupp m hIn
    have hsum0 : (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, (if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) then min 1 (vC m / 28) else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro j hj; by_cases hp : (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b'))
      · exfalso; (have hbound := hbc.1 (j / 28) m hp.1 hp.2.1 hp.2.2); exact hIn ⟨hbound.1, hbound.2.1⟩
      · rw [if_neg hp]
    rw [hsum0, hvc0]
private theorem cofactor_rewrite_aux_k7q2
    (ε N Y L0 U : ℝ) (hε : 0 < ε) (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8)
    (hN2 : 2 ≤ N) (hlogN : 1000 ≤ Real.log N)
    (hY : Y = localization N ε)
    (hL0def : L0 = Y ^ (119 / 135 : ℝ)) (hUdef : U = Y ^ (1 - delta ε))
    (Mb : ℕ → ℝ) (hMb : ∀ b, Mb b = min ((2:ℝ)^b * L0) U)
    (vC : ℕ → ℝ) (hv0 : ∀ m, 0 ≤ vC m) (hv28 : ∀ m, vC m ≤ 28)
    (hvsupp : ∀ m : ℕ, ¬(L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U) → vC m = 0)
    (h2Y : 2 * Y ≤ N) (hAY : windowLength N ε ≤ Y)
    (n : ℕ) (hn : n ∈ window N ε) (model : Bool) :
    (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
      weightedCofactors model N Y (Mb (j / 28)) n
        (fun m => if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧
             ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b'))
           then min 1 (vC m / 28) else 0)) =
    ∑ a ∈ sourceSet model N Y n 1, ∑ l ∈ a.primeFactors, vC (a / l) := by
  (have hNpos : 0 < N := by linarith); (have hN1 : 1 < N := by linarith); (have hYpos : 0 < Y := by rw [hY]; unfold localization; exact Real.rpow_pos_of_pos hNpos _); (have hY1 : 1 < Y := by rw [hY]; unfold localization; exact Real.one_lt_rpow hN1 (by linarith)); unfold window at hn; obtain ⟨hnIoc, hnEven⟩ := mem_filter.mp hn; obtain ⟨hfloorN_lt, hn_le_floor⟩ := mem_Ioc.mp hnIoc; (have hN_lt_n : N < (n:ℝ) := by (have h1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N); (have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ (n:ℝ) := by (have : ⌊N⌋₊ + 1 ≤ n := by omega); exact_mod_cast this); linarith); (have hn_gt2 : 2 < n := by (have h2N : (2:ℝ) ≤ N := by exact_mod_cast hN2); (have hm_lt : (n:ℝ) > 2 := by linarith); exact_mod_cast hm_lt)
  have hn_not_prime : ¬ n.Prime := by
    intro hnp; (have h2dvd : 2 ∣ n := even_iff_two_dvd.mp hnEven); (have hcases := (Nat.dvd_prime hnp).mp h2dvd); rcases hcases with h | h
    · norm_num at h
    · omega
  (have hApos : 0 < windowLength N ε := by unfold windowLength; exact Real.rpow_pos_of_pos hNpos _); (have hn_le : (n:ℝ) ≤ N + windowLength N ε := by (have h1 : (n:ℝ) ≤ (⌊N + windowLength N ε⌋₊ : ℝ) := by exact_mod_cast hn_le_floor); (have h2 : (⌊N + windowLength N ε⌋₊ : ℝ) ≤ N + windowLength N ε := Nat.floor_le (by linarith)); linarith)
  let P : ℕ → ℕ → Prop := fun m p => p.Prime ∧
    (if model then Y < ((m * p : ℕ) : ℝ) ∧ ((m * p : ℕ) : ℝ) ≤ 2 * Y
     else m * p ≤ n ∧ ((m * p : ℕ) : ℝ) ≤ 2 * Y ∧ (n - m * p).Prime ∧
       N - Y < ((n - m * p : ℕ) : ℝ) ∧ ((n - m * p : ℕ) : ℝ) ≤ N)
  let S0 : Finset ℕ := sourceSet model N Y n 1
  have hwt_eq : ∀ j : ℕ, weightedCofactors model N Y (Mb (j / 28)) n (fun m => if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) then min 1 (vC m / 28) else 0) = ∑ m ∈ range (n + 1), (if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) then min 1 (vC m / 28) else 0) * (cofactorCount model N Y n m : ℝ) := by
    intro j; unfold weightedCofactors; rw [Finset.sum_filter]; dsimp only; apply Finset.sum_congr rfl; intro m hm; by_cases hInB : Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28)
    · by_cases hFB : (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b'))
      · rw [if_pos hInB, if_pos hFB]
      · rw [if_pos hInB, if_neg hFB]
    · have hFB : ¬(Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) := fun h => hInB ⟨h.1, h.2.1⟩
      rw [if_neg hInB, if_neg hFB]; ring
  rw [Finset.sum_congr rfl (fun j hj => hwt_eq j)]; rw [Finset.sum_comm]; (have hsum_v : ∀ m : ℕ, (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, (if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) then min 1 (vC m / 28) else 0) * (cofactorCount model N Y n m : ℝ)) = vC m * (cofactorCount model N Y n m : ℝ) := by intro m; rw [← Finset.sum_mul]; rw [wt_sum_eq_vCore_k7q2 ε N Y L0 U hε hε0 hY hN2 hlogN hL0def hUdef Mb hMb vC hv0 hv28 hvsupp m]); rw [Finset.sum_congr rfl (fun m hm => hsum_v m)]; (have hcof_expand : ∀ m : ℕ, (cofactorCount model N Y n m : ℝ) = ∑ p ∈ range (n + 1), (if P m p then (1:ℝ) else 0) := by intro m; unfold cofactorCount; exact (Finset.sum_boole (p := fun p => P m p) (s := range (n + 1))).symm)
  have hstep1 : (∑ m ∈ range (n + 1), vC m * (cofactorCount model N Y n m : ℝ)) = ∑ m ∈ range (n + 1), ∑ p ∈ range (n + 1), (if P m p then vC m else (0:ℝ)) := by
    apply Finset.sum_congr rfl; intro m hm; rw [hcof_expand m, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp; by_cases hP : P m p
    · rw [if_pos hP, if_pos hP]; ring
    · rw [if_neg hP, if_neg hP]; ring
  rw [hstep1, Finset.sum_comm]
  have hP_iff : ∀ p m : ℕ, p.Prime → (P m p ↔ m * p ∈ S0) := by
    intro p m hp; by_cases hmodel : model = true
    · subst model
      dsimp only [P, S0]; unfold sourceSet; simp only [if_true, mem_filter, mem_Icc, one_dvd, true_and]; constructor
      · rintro ⟨_, hYlt, hYle⟩; (have hmp_le_N : (m * p : ℕ) ≤ n := by (have hR : ((m * p : ℕ) : ℝ) ≤ 2 * Y := hYle); (have h2Yn : 2 * Y ≤ (n:ℝ) := by linarith); (have hmn : ((m * p : ℕ) : ℝ) ≤ (n:ℝ) := le_trans hR h2Yn); exact_mod_cast hmn); (have hmp_ge1 : 1 ≤ m * p := by (have : (1:ℝ) < ((m * p : ℕ) : ℝ) := lt_trans hY1 hYlt); exact_mod_cast this.le); exact ⟨⟨hmp_ge1, hmp_le_N⟩, ⟨hYlt, hYle⟩⟩
      · rintro ⟨⟨hge1, hleN⟩, hYlt, hYle⟩; exact ⟨hp, hYlt, hYle⟩
    · have hmodelf : model = false := by cases model <;> simp_all
      subst model; dsimp only [P, S0]; unfold sourceSet; simp only [Bool.false_eq_true, if_false, mem_filter, mem_Icc, one_dvd, true_and]; constructor
      · intro hcond; rcases hcond with ⟨_, hleN, _, hnaP, hlow, hhigh⟩; (have ha_le_n : m * p ≤ n := hleN); (have hna_eq : ((n - m * p : ℕ) : ℝ) = (n:ℝ) - ((m * p : ℕ) : ℝ) := Nat.cast_sub ha_le_n); (have ha_lt_AY : ((m * p : ℕ) : ℝ) < windowLength N ε + Y := by (have h1 : N - Y < ((n - m * p : ℕ) : ℝ) := hlow); rw [hna_eq] at h1; linarith); (have ha_le_2Y : ((m * p : ℕ) : ℝ) ≤ 2 * Y := by linarith); (have hmp_pos : 1 ≤ m * p := by by_contra h; (have h0 : m * p = 0 := by omega); rw [h0, Nat.sub_zero] at hnaP; exact hn_not_prime hnaP); exact ⟨⟨hmp_pos, ha_le_n⟩, hnaP, hlow, hhigh⟩
      · intro hmem; rcases hmem with ⟨⟨hpos, hleN⟩, hnaP, hlow, hhigh⟩; (have hna_eq : ((n - m * p : ℕ) : ℝ) = (n:ℝ) - ((m * p : ℕ) : ℝ) := Nat.cast_sub hleN); (have ha_lt_AY : ((m * p : ℕ) : ℝ) < windowLength N ε + Y := by (have h1 : N - Y < ((n - m * p : ℕ) : ℝ) := hlow); rw [hna_eq] at h1; linarith); (have ha_le_2Y : ((m * p : ℕ) : ℝ) ≤ 2 * Y := by linarith); refine ⟨hp, hleN, ha_le_2Y, hnaP, hlow, hhigh⟩
  have hinner_eq : ∀ p : ℕ, (∑ m ∈ range (n + 1), (if P m p then vC m else (0:ℝ))) = ∑ a ∈ S0, (if p.Prime ∧ p ∣ a then vC (a / p) else 0) := by
    intro p; by_cases hp : p.Prime
    · have hPiff : ∀ m, P m p ↔ m * p ∈ S0 := fun m => hP_iff p m hp
      (have hRHS : (∑ a ∈ S0, (if p.Prime ∧ p ∣ a then vC (a / p) else 0)) = ∑ a ∈ S0.filter (fun a => p ∣ a), vC (a / p) := by rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro a ha; simp [hp]); rw [hRHS]; rw [← Finset.sum_filter]; (have hmA : (range (n+1)).filter (fun m => P m p) = (range (n+1)).filter (fun m => m*p ∈ S0) := by apply Finset.filter_congr; intro m hm; exact hPiff m); rw [hmA]; refine Finset.sum_nbij' (fun m => m * p) (fun a => a / p) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_filter] at hm ⊢; rcases hm with ⟨hmr, hSm⟩; exact ⟨hSm, ⟨m, by rw [Nat.mul_comm]⟩⟩
      · intro a ha
        rw [mem_filter] at ha ⊢; rcases ha with ⟨hS, hdiv⟩; refine ⟨?_, ?_⟩
        · rw [mem_range]; (have ha_le_n : a ≤ n := (sourceSet_bounds model N Y n 1 a hS).2); (have hle : a / p ≤ a := Nat.div_le_self a p); omega
        · (have hmul : a / p * p = a := Nat.div_mul_cancel hdiv); rw [hmul]; exact hS
      · intro m hm; rw [Nat.mul_comm m p]; exact Nat.mul_div_right m hp.pos
      · intro a ha; rw [mem_filter] at ha; exact Nat.div_mul_cancel ha.2
      · intro m hm; rw [show (m * p) / p = m from by rw [Nat.mul_comm m p]; exact Nat.mul_div_right m hp.pos]
    · have hLHS : (∑ m ∈ range (n + 1), (if P m p then vC m else (0:ℝ))) = 0 := by apply Finset.sum_eq_zero; intro m hm; (have hPfalse : ¬ P m p := fun h => hp h.1); rw [if_neg hPfalse]
      (have hRHS : (∑ a ∈ S0, (if p.Prime ∧ p ∣ a then vC (a / p) else 0)) = 0 := by apply Finset.sum_eq_zero; intro a ha; (have hPf : ¬(p.Prime ∧ p ∣ a) := fun h => hp h.1); rw [if_neg hPf]); rw [hLHS, hRHS]
  rw [Finset.sum_congr rfl (fun p hp => hinner_eq p)]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a ha; (have ha_bounds := sourceSet_bounds model N Y n 1 a ha); (have ha_pos : 0 < a := ha_bounds.1); (have ha_le_n : a ≤ n := ha_bounds.2)
  have hfilt : (range (n + 1)).filter (fun p => p.Prime ∧ p ∣ a) = a.primeFactors := by
    ext p; rw [mem_filter, mem_range, Nat.mem_primeFactors]; constructor
    · rintro ⟨_, hp, hdvd⟩; exact ⟨hp, hdvd, by omega⟩
    · rintro ⟨hp, hdvd, _⟩; (have hle : p ≤ a := Nat.le_of_dvd ha_pos hdvd); exact ⟨by omega, hp, hdvd⟩
  rw [← hfilt]; rw [← Finset.sum_filter]
private lemma eventually_pow_le_k7q2 (a b C tol : ℝ) (hC : 0 < C) (htol : 0 < tol)
    (hab : a < b) : ∀ᶠ N : ℝ in Filter.atTop, C * N ^ a ≤ tol * N ^ b := by
  rw [Filter.eventually_atTop]; refine ⟨max 1 ((C / tol) ^ (1 / (b - a))), fun N hN => ?_⟩; (have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN); (have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1); (have hdpos : 0 < b - a := by linarith); (have hCtpos : 0 < C / tol := div_pos hC htol); (have hNge : (C / tol) ^ (1 / (b - a)) ≤ N := le_trans (le_max_right _ _) hN); (have hbase : C / tol ≤ N ^ (b - a) := by (have hmono := Real.rpow_le_rpow (Real.rpow_pos_of_pos hCtpos _).le hNge hdpos.le); (have heq : ((C / tol) ^ (1 / (b - a))) ^ (b - a) = C / tol := by rw [show (1 : ℝ) / (b - a) = (b - a)⁻¹ by rw [one_div]]; exact Real.rpow_inv_rpow hCtpos.le (ne_of_gt hdpos)); rwa [heq] at hmono); (have hC_le : C ≤ tol * N ^ (b - a) := by (have := mul_le_mul_of_nonneg_right hbase htol.le); rw [div_mul_cancel₀ C htol.ne'] at this; simpa [mul_comm] using this); (have hNsplit : N ^ b = N ^ a * N ^ (b - a) := by rw [← Real.rpow_add hNpos]; ring_nf); rw [hNsplit]
  calc C * N ^ a ≤ (tol * N ^ (b - a)) * N ^ a :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hNpos.le _)
    _ = tol * (N ^ a * N ^ (b - a)) := by ring
private lemma eventually_log_pow_mul_pow_le_k7q2 (k : ℕ) (hk : 1 ≤ k) (a b C tol : ℝ)
    (hC : 0 < C) (htol : 0 < tol) (hab : a < b) :
    ∀ᶠ N : ℝ in Filter.atTop, C * (Real.log N) ^ k * N ^ a ≤ tol * N ^ b := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set c : ℝ := (b - a) / (2 * k) with hc
  (have hcpos : 0 < c := by rw [hc]; apply div_pos (by linarith) (by positivity)); (have hac : a + c * k < b := by rw [hc]; field_simp; linarith); (have hpow := eventually_pow_le_k7q2 (a + c * k) b (C / c ^ k) tol (div_pos hC (pow_pos hcpos k)) htol hac); filter_upwards [hpow, Filter.eventually_ge_atTop (1:ℝ)] with N hle hN1; (have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1); (have hlog_le : Real.log N ≤ N ^ c / c := Real.log_le_rpow_div hNpos.le hcpos); (have hlog_nonneg : 0 ≤ Real.log N := by (have : (1:ℝ) ≤ N := hN1); exact Real.log_nonneg this); (have hlogk : (Real.log N) ^ k ≤ N ^ (c * k) / c ^ k := by (have h1 : (Real.log N) ^ k ≤ (N ^ c / c) ^ k := pow_le_pow_left₀ hlog_nonneg hlog_le k); (have h2 : (N ^ c / c) ^ k = (N ^ c) ^ k / c ^ k := div_pow _ _ _); (have h3 : (N ^ c) ^ k = N ^ (c * k) := by rw [← Real.rpow_natCast (N ^ c) k, ← Real.rpow_mul hNpos.le]); rwa [h2, h3] at h1); (have hNpow_nonneg : 0 ≤ N ^ a := Real.rpow_nonneg hNpos.le _)
  calc C * (Real.log N) ^ k * N ^ a
      ≤ C * (N ^ (c * k) / c ^ k) * N ^ a := by
        have := mul_le_mul_of_nonneg_left hlogk (by positivity : 0 ≤ C * N ^ a)
        nlinarith
    _ = (C / c ^ k) * (N ^ a * N ^ (c * k)) := by ring
    _ ≤ (C / c ^ k) * N ^ (a + c * k) := by
        rw [← Real.rpow_add hNpos]
    _ ≤ tol * N ^ b := by simpa [mul_comm, mul_assoc] using hle
private lemma eventually_div_log_pow_le_k7q2 (k : ℕ) (hk : 1 ≤ k) (C tol : ℝ)
    (hC : 0 < C) (htol : 0 < tol) :
    ∀ᶠ N : ℝ in Filter.atTop, C / (Real.log N) ^ k ≤ tol := by
  rw [Filter.eventually_atTop]; refine ⟨Real.exp (max 1 (C / tol) + 1), fun N hN => ?_⟩; (have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN); (have hlog : max 1 (C / tol) + 1 ≤ Real.log N := by (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h); (have hlog1 : 1 ≤ Real.log N := by linarith [le_max_left 1 (C / tol)]); (have hlogC : C / tol ≤ Real.log N := by linarith [le_max_right 1 (C / tol)]); (have hpowge : Real.log N ≤ (Real.log N) ^ k := by (have := pow_le_pow_right₀ hlog1 hk); simpa using this); (have h1 : C / tol ≤ (Real.log N) ^ k := le_trans hlogC hpowge); (have h2 : C ≤ tol * (Real.log N) ^ k := by (have := mul_le_mul_of_nonneg_right h1 htol.le); rw [div_mul_cancel₀ C htol.ne'] at this; simpa [mul_comm] using this); rw [div_le_iff₀ (pow_pos (by linarith) k)]; exact h2
private lemma sum_inv_sq_le_k7q2 (S : Finset ℕ) (N0 : ℕ) (hN0 : 2 ≤ N0)
    (hS : ∀ l ∈ S, N0 ≤ l) :
    (∑ l ∈ S, (1:ℝ) / (l:ℝ)^2) ≤ 2 / (N0:ℝ) := by
  set M := S.sup id + 1
  (have hsub : S ⊆ Finset.Ioo (N0 - 1) M := by intro l hl; rw [Finset.mem_Ioo]; (have h1 : N0 ≤ l := hS l hl); (have h2 : l ≤ S.sup id := le_sup (f := id) hl); omega); (have hnonneg : ∀ i ∈ Finset.Ioo (N0 - 1) M, i ∉ S → 0 ≤ (1:ℝ)/(i:ℝ)^2 := by intro i hi hiS; positivity)
  calc ∑ l∈S, (1:ℝ)/(l:ℝ)^2
      ≤ ∑ i∈Finset.Ioo (N0 - 1) M, (1:ℝ)/(i:ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = ∑ i∈Finset.Ioo (N0 - 1) M, ((i:ℝ)^2)⁻¹ := by
        apply Finset.sum_congr rfl; intro i hi; rw [one_div]
    _ ≤ 2 / (((N0 - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le (N0 - 1) M
    _ = 2 / (N0:ℝ) := by
        have hcast : ((N0 - 1 : ℕ) : ℝ) + 1 = (N0:ℝ) := by
          have h1 : 1 ≤ N0 := by omega
          rw [Nat.cast_sub h1]; norm_num
        rw [hcast]
private lemma prime_interval_card_upper_k7q2 (s : Finset ℕ) (b : ℝ) (hb : 1 < b)
    (hs : ∀ l ∈ s, l.Prime ∧ (l:ℝ) ≤ b) :
    (s.card : ℝ) ≤ (2 * Real.log 4 + 4) * b / Real.log b := by
  (have hsub : s ⊆ Nat.primesLE ⌊b⌋₊ := by intro l hl; exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs l hl).2, (hs l hl).1⟩); (have hcard : s.card ≤ Nat.primeCounting ⌊b⌋₊ := by rw [← Nat.primesLE_card_eq_primeCounting]; exact Finset.card_le_card hsub); (have hcast : (s.card : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ) := by exact_mod_cast hcard); exact hcast.trans (primeCounting_upper_k7q2 b hb)
private lemma sum_div_le_card_k7q2 (S0 R : Finset ℕ) (vC : ℕ → ℝ) (l : ℕ)
    (hl : 0 < l) (hv : ∀ m, 0 ≤ vC m ∧ vC m ≤ 28)
    (hmap : ∀ a ∈ S0, l ∣ a → vC (a / l) ≠ 0 → a / l ∈ R) :
    (∑ a ∈ S0, if l ∣ a then vC (a / l) else 0) ≤ 28 * (R.card : ℝ) := by
  let S' : Finset ℕ := (S0.filter (fun a => l ∣ a)).filter (fun a => vC (a / l) ≠ 0)
  have hsum1 : (∑ a ∈ S0, if l ∣ a then vC (a / l) else 0) =
      ∑ a ∈ S0.filter (fun a => l ∣ a), vC (a / l) :=
    (Finset.sum_filter (p := fun a => l ∣ a) (s := S0) (f := fun a => vC (a / l))).symm
  have hsum2 : (∑ a ∈ S0.filter (fun a => l ∣ a), vC (a / l)) = ∑ a ∈ S', vC (a / l) := by
    rw [show S' = (S0.filter (fun a => l ∣ a)).filter (fun a => vC (a / l) ≠ 0) from rfl]; rw [Finset.sum_filter (p := fun a => vC (a / l) ≠ 0) (s := S0.filter (fun a => l ∣ a)) (f := fun a => vC (a / l))]; apply Finset.sum_congr rfl; intro a ha; by_cases h0 : vC (a / l) = 0
    · rw [if_neg (by simp [h0])]; exact h0
    · rw [if_pos (by simpa using h0)]
  have hsum := hsum1.trans hsum2
  have hcard : S'.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun a => a / l)
    · intro a ha; change a ∈ S' at ha; dsimp only [S'] at ha; simp only [mem_filter] at ha; exact hmap a ha.1.1 ha.1.2 ha.2
    · intro a1 ha1 a2 ha2 heq; change a1 ∈ S' at ha1; change a2 ∈ S' at ha2; dsimp only [S'] at ha1 ha2; simp only [mem_filter] at ha1 ha2; (have h1 : a1 / l * l = a1 := Nat.div_mul_cancel ha1.1.2); (have h2 : a2 / l * l = a2 := Nat.div_mul_cancel ha2.1.2); change a1 / l = a2 / l at heq; rw [← h1, ← h2, heq]
  have hsumle : ∑ a ∈ S', vC (a / l) ≤ 28 * (S'.card : ℝ) := by
    calc ∑ a ∈ S', vC (a / l) ≤ ∑ _a ∈ S', (28:ℝ) := by
          apply Finset.sum_le_sum; intro a ha; exact (hv (a / l)).2
      _ = 28 * (S'.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum]; exact hsumle.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num))
private lemma gM_mul_small_k7q2 (Y : ℝ) (l m : ℕ) (hl : l.Prime)
    (hlz : (l:ℝ) < Y ^ (16 / 135 : ℝ)) :
    ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ l * m)).card =
    ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card := by
  have hfilter : (pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ l * m) = (pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m) := by
    apply Finset.filter_congr; intro pq hpq; (have hmem := (mem_filter.mp hpq).2); (have hp : pq.1.Prime := hmem.1); (have hq : pq.2.Prime := hmem.2.2.2.1); (have hpgt : Y ^ (16 / 135 : ℝ) < (pq.1 : ℝ) := hmem.2.1); (have hqgt : Y ^ (16 / 135 : ℝ) < (pq.2 : ℝ) := hmem.2.2.2.2.1); (have hlp : l < pq.1 := by (have : (l:ℝ) < (pq.1:ℝ) := lt_trans hlz hpgt); exact_mod_cast this); (have hlq : l < pq.2 := by (have : (l:ℝ) < (pq.2:ℝ) := lt_trans hlz hqgt); exact_mod_cast this); (have hqp : pq.2 < pq.1 := by (have := hmem.2.2.2.2.2.1); (have hmin := lt_of_lt_of_le this (min_le_left _ _)); exact_mod_cast hmin); (have hne : pq.1 ≠ pq.2 := by omega); (have hcop : Nat.Coprime pq.1 pq.2 := (Nat.coprime_primes hp hq).mpr hne); constructor
    · intro hd
      (have hp_dvd : pq.1 ∣ pq.1 * pq.2 := Nat.dvd_mul_right pq.1 pq.2); (have hpq1 : pq.1 ∣ l * m := dvd_trans hp_dvd hd)
      have hnotpl : ¬ pq.1 ∣ l := by
        intro h; (have := (Nat.dvd_prime hl).mp h); rcases this with h1 | h1
        · exact hp.ne_one h1
        · omega
      have hp_m : pq.1 ∣ m := by
        rcases (hp.dvd_mul).mp hpq1 with h | h
        · exact absurd h hnotpl
        · exact h
      have hq_m : pq.2 ∣ m := by
        (have hq_dvd : pq.2 ∣ pq.1 * pq.2 := by rw [Nat.mul_comm]; exact Nat.dvd_mul_right pq.2 pq.1); (have hq1 : pq.2 ∣ l * m := dvd_trans hq_dvd hd)
        have hnotql : ¬ pq.2 ∣ l := by
          intro h; (have := (Nat.dvd_prime hl).mp h); rcases this with h1 | h1
          · exact hq.ne_one h1
          · omega
        rcases (hq.dvd_mul).mp hq1 with h | h
        · exact absurd h hnotql
        · exact h
      exact hcop.mul_dvd_of_dvd_of_dvd hp_m hq_m
    · intro hd; exact dvd_mul_of_dvd_right hd l
  rw [hfilter]
private lemma primeFactors_prime_k7q2 {l : ℕ} (hl : l.Prime) : l.primeFactors = {l} := by
  ext p; rw [Nat.mem_primeFactors, mem_singleton]; constructor
  · rintro ⟨hp, hdvd, _⟩
    rcases (Nat.dvd_prime hl).mp hdvd with h | h
    · exact absurd h hp.ne_one
    · exact h
  · rintro rfl; exact ⟨hl, dvd_refl _, hl.ne_zero⟩
private lemma perA_defect_k7q2 (ε Y : ℝ) (hε : 0 < ε)
    (hY : 1 < Y) (hYlarge : (2:ℝ)^15 < Y)
    (hδpos : 0 < delta ε) (hδcut : delta ε ≤ 16 / 135)
    (a : ℕ) (ha_pos : 0 < a) (ha_2Y : (a:ℝ) ≤ 2 * Y) :
    let zlo : ℝ := Y ^ delta ε
    let zhi : ℝ := Y ^ (16 / 135 : ℝ)
    let L0 : ℝ := Y ^ (119 / 135 : ℝ)
    let U : ℝ := Y ^ (1 - delta ε)
    let gM : ℕ → ℕ := fun m =>
      ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
    let Sset : ℕ → Finset ℕ := fun m =>
      m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
    let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
    let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
    let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
    let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
    let F : ℕ → ℝ := fun a => if zlo ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < zhi then (gM a : ℝ) else 0
    let LS : ℕ → ℝ := fun a => ∑ l ∈ Sset a, vC (a / l)
    let Exc : ℕ → Prop := fun a => RP a ∧
      ((∃ l ∈ Sset a, l * l ∣ a) ∨ (∃ l ∈ Sset a, ¬ InI (a / l)))
    |F a - LS a| ≤ 28 * (if Exc a then (1:ℝ) else 0) := by
  intro zlo zhi L0 U gM Sset RP InI theta vC F LS Exc; (have hYpos : 0 < Y := lt_trans zero_lt_one hY); (have hzlo1 : 1 < zlo := Real.one_lt_rpow hY hδpos); (have hzhi_ge : zlo ≤ zhi := Real.rpow_le_rpow_of_exponent_le hY.le hδcut); (have hL0pos : 0 < L0 := Real.rpow_pos_of_pos hYpos _); (have hUpos : 0 < U := Real.rpow_pos_of_pos hYpos _); (have hLU : L0 ≤ U := by apply Real.rpow_le_rpow_of_exponent_le hY.le; linarith)
  have hmain : ∀ (aa : ℕ), 0 < aa → aa ≠ 1 → (aa:ℝ) ≤ 2 * Y → |F aa - LS aa| ≤ 28 * (if Exc aa then (1:ℝ) else 0) := by
    intro aa haa_pos haa_ne haa_2Y; (have hqprime : (aa.minFac).Prime := Nat.minFac_prime haa_ne); (have hqdvd : aa.minFac ∣ aa := Nat.minFac_dvd aa); (have hq_le_aa : aa.minFac ≤ aa := Nat.le_of_dvd haa_pos hqdvd)
    have hF_le28 : F aa ≤ 28 := by
      dsimp only [F]; split_ifs with hcond
      · (have hg := gMult_le_k7q2 Y aa (by omega) haa_2Y hYlarge); exact_mod_cast hg
      · norm_num
    (have hF_nonneg : 0 ≤ F aa := by dsimp only [F]; split_ifs <;> positivity); (have hLS_nonneg : 0 ≤ LS aa := by dsimp only [LS]; apply Finset.sum_nonneg; intro l hl; dsimp only [vC]; split_ifs <;> positivity); by_cases hR : RP aa
    · have hzlo_le_q : zlo ≤ (aa.minFac : ℝ) := hR aa.minFac hqprime hqdvd
      by_cases hSempty : Sset aa = ∅
      · have hF0 : F aa = 0 := by dsimp only [F]; (have hnot : ¬ (zlo ≤ (aa.minFac:ℝ) ∧ (aa.minFac:ℝ) < zhi) := by intro h; (have hmemPF : aa.minFac ∈ aa.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqdvd, by omega⟩); (have hmemS : aa.minFac ∈ Sset aa := by dsimp only [Sset]; rw [mem_filter]; exact ⟨hmemPF, hzlo_le_q, h.2⟩); rw [hSempty] at hmemS; simp at hmemS); rw [if_neg hnot]
        (have hLS0 : LS aa = 0 := by dsimp only [LS]; rw [hSempty]; simp); rw [hF0, hLS0]; by_cases hE : Exc aa <;> simp [hE] <;> norm_num
      · have hSne : (Sset aa).Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
        (have hSne : (Sset aa).Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty); (have hωpos : 0 < (Sset aa).card := Finset.card_pos.mpr hSne); (have hωR : (0 : ℝ) < ((Sset aa).card : ℝ) := by exact_mod_cast hωpos); obtain ⟨l0, hl0⟩ := hSne; dsimp only [Sset] at hl0; rw [mem_filter] at hl0; obtain ⟨hl0pf, hl0lo, hl0hi⟩ := hl0; (have hl0p : l0.Prime := (Nat.mem_primeFactors.mp hl0pf).1); (have hl0dvd : l0 ∣ aa := (Nat.mem_primeFactors.mp hl0pf).2.1); (have hq_le_l0 : aa.minFac ≤ l0 := Nat.minFac_le_of_dvd hl0p.two_le hl0dvd); (have hq_lt_zhi : (aa.minFac : ℝ) < zhi := by (have : (aa.minFac : ℝ) ≤ (l0 : ℝ) := by exact_mod_cast hq_le_l0); linarith); (have hF_eq : F aa = (gM aa : ℝ) := by dsimp only [F]; rw [if_pos ⟨hzlo_le_q, hq_lt_zhi⟩]); (have h_lfacts : ∀ l ∈ Sset aa, InI (aa / l) → vC (aa / l) = (gM aa : ℝ) * theta (aa / l) := by intro l hl; dsimp only [Sset] at hl; rw [mem_filter] at hl; obtain ⟨hlpf, hllo, hlhi⟩ := hl; (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hldvd : l ∣ aa := (Nat.mem_primeFactors.mp hlpf).2.1); (have hmul : aa / l * l = aa := Nat.div_mul_cancel hldvd); (have hm_ne : aa / l ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega); (have hmR : RP (aa / l) := by intro p hp hpm; apply hR p hp; (have hpa : p ∣ aa / l * l := dvd_mul_of_dvd_left hpm l); rwa [hmul] at hpa); (have hg_eq : gM (aa / l) = gM aa := by (have hgg := gM_mul_small_k7q2 Y l (aa / l) hlp hlhi); dsimp only [gM] at hgg ⊢; rw [Nat.mul_comm l (aa / l), hmul] at hgg; exact hgg.symm); intro hI; dsimp only [vC]; rw [if_pos ⟨hmR, hI⟩]; rw [hg_eq])
        have htheta_le : ∀ l ∈ Sset aa, theta (aa / l) ≤ 1 / ((Sset aa).card : ℝ) := by
          intro l hl; dsimp only [Sset] at hl; rw [mem_filter] at hl; obtain ⟨hlpf, hllo, hlhi⟩ := hl; (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hldvd : l ∣ aa := (Nat.mem_primeFactors.mp hlpf).2.1); (have hmul : aa / l * l = aa := Nat.div_mul_cancel hldvd); (have hm_ne : aa / l ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega)
          have hpf_a : aa.primeFactors = (aa / l).primeFactors ∪ {l} := by
            calc aa.primeFactors = (aa / l * l).primeFactors := by rw [hmul]
              _ = (aa / l).primeFactors ∪ l.primeFactors := Nat.primeFactors_mul hm_ne hlp.ne_zero
              _ = (aa / l).primeFactors ∪ {l} := by rw [primeFactors_prime_k7q2 hlp]
          (have hS_a_union : Sset aa = Sset (aa / l) ∪ {l} := by dsimp only [Sset]; rw [hpf_a, Finset.filter_union, Finset.filter_singleton, if_pos ⟨hllo, hlhi⟩]); (have hcard_le : (Sset aa).card ≤ (Sset (aa / l)).card + 1 := by rw [hS_a_union]; (have := Finset.card_union_le (Sset (aa / l)) ({l} : Finset ℕ)); simpa using this); dsimp only [theta]; apply one_div_le_one_div_of_le
          · exact_mod_cast hωpos
          · exact_mod_cast hcard_le
        have htheta_eq : ∀ l ∈ Sset aa, ¬ (l * l ∣ aa) → theta (aa / l) = 1 / ((Sset aa).card : ℝ) := by
          intro l hl hnotsq; dsimp only [Sset] at hl; rw [mem_filter] at hl; obtain ⟨hlpf, hllo, hlhi⟩ := hl; (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hldvd : l ∣ aa := (Nat.mem_primeFactors.mp hlpf).2.1); (have hmul : aa / l * l = aa := Nat.div_mul_cancel hldvd); (have hm_ne : aa / l ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega)
          have hpf_a : aa.primeFactors = (aa / l).primeFactors ∪ {l} := by
            calc aa.primeFactors = (aa / l * l).primeFactors := by rw [hmul]
              _ = (aa / l).primeFactors ∪ l.primeFactors := Nat.primeFactors_mul hm_ne hlp.ne_zero
              _ = (aa / l).primeFactors ∪ {l} := by rw [primeFactors_prime_k7q2 hlp]
          (have hS_a_union : Sset aa = Sset (aa / l) ∪ {l} := by dsimp only [Sset]; rw [hpf_a, Finset.filter_union, Finset.filter_singleton, if_pos ⟨hllo, hlhi⟩]); (have hnotmem : l ∉ Sset (aa / l) := by intro hm; dsimp only [Sset] at hm; rw [mem_filter] at hm; (have hldvd_m : l ∣ aa / l := (Nat.mem_primeFactors.mp hm.1).2.1); rcases hldvd_m with ⟨k, hk⟩; apply hnotsq; refine ⟨k, ?_⟩; (have : aa = l * l * k := by rw [← hmul, hk]; ring); exact this); (have hcard : (Sset (aa / l)).card + 1 = (Sset aa).card := by (have hdisj : Disjoint (Sset (aa / l)) ({l} : Finset ℕ) := Finset.disjoint_singleton_right.mpr hnotmem); rw [hS_a_union, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]); dsimp only [theta]; rw [← hcard, Nat.cast_add, Nat.cast_one]
        by_cases hExc : Exc aa
        · have hle : LS aa ≤ F aa := by
            dsimp only [LS]; rw [hF_eq]
            have hconst : ∀ l ∈ Sset aa, vC (aa / l) ≤ (gM aa : ℝ) * (1 / ((Sset aa).card : ℝ)) := by
              intro l hl; by_cases hI : InI (aa / l)
              · (have h1 := h_lfacts l hl hI); rw [h1]; (have hth := htheta_le l hl); (have hg_nonneg : (0:ℝ) ≤ (gM aa : ℝ) := Nat.cast_nonneg _); nlinarith
              · have h0 : vC (aa / l) = 0 := by dsimp only [vC]; rw [if_neg]; intro h; exact hI h.2
                rw [h0]; (have hg_nonneg : (0:ℝ) ≤ (gM aa : ℝ) := Nat.cast_nonneg _); (have hωnonneg : (0:ℝ) ≤ ((Sset aa).card : ℝ) := Nat.cast_nonneg _); (have hthpos : 0 ≤ 1 / ((Sset aa).card : ℝ) := one_div_nonneg.mpr hωnonneg); nlinarith
            calc ∑ l ∈ Sset aa, vC (aa / l)
                ≤ ∑ _l ∈ Sset aa, ((gM aa : ℝ) * (1 / ((Sset aa).card : ℝ))) :=
                  Finset.sum_le_sum hconst
              _ = (gM aa : ℝ) * (1 / ((Sset aa).card : ℝ)) * ((Sset aa).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ = (gM aa : ℝ) := by
                  rw [mul_assoc, one_div, inv_mul_cancel₀ hωR.ne', mul_one]
          (have habs : |F aa - LS aa| = F aa - LS aa := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]); rw [habs, if_pos hExc]; linarith [hF_le28, hLS_nonneg]
        · have hOldNot : ¬ ((∃ l ∈ Sset aa, l * l ∣ aa) ∨ (∃ l ∈ Sset aa, ¬ InI (aa / l))) := fun ho => hExc ⟨hR, ho⟩
          (have hno1 : ∀ l ∈ Sset aa, ¬ (l * l ∣ aa) := by intro l hl hsq; exact hOldNot (Or.inl ⟨l, hl, hsq⟩)); (have hno2 : ∀ l ∈ Sset aa, InI (aa / l) := by intro l hl; by_contra hnot; exact hOldNot (Or.inr ⟨l, hl, hnot⟩))
          have hLS_eq : LS aa = F aa := by
            dsimp only [LS]
            calc ∑ l ∈ Sset aa, vC (aa / l)
                = ∑ _l ∈ Sset aa, ((gM aa : ℝ) * (1 / ((Sset aa).card : ℝ))) := by
                  apply Finset.sum_congr rfl
                  intro l hl
                  rw [h_lfacts l hl (hno2 l hl), htheta_eq l hl (hno1 l hl)]
              _ = (gM aa : ℝ) * (1 / ((Sset aa).card : ℝ)) * ((Sset aa).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ = (gM aa : ℝ) := by
                  rw [mul_assoc, one_div, inv_mul_cancel₀ hωR.ne', mul_one]
              _ = F aa := by rw [hF_eq]
          rw [hLS_eq, sub_self, if_neg hExc]; norm_num
    · -- not rough
      dsimp only [RP] at hR; (have hex := not_forall.mp hR); obtain ⟨p, hpnot⟩ := hex; (have h1 := not_imp.mp hpnot); (have h2 := not_imp.mp h1.2); (have hpp : p.Prime := h1.1); (have hp_dvd_aa : p ∣ aa := h2.1); (have hp_lt_zlo : ¬ zlo ≤ (p:ℝ) := h2.2); (have hp_lt_zlo' : (p:ℝ) < zlo := lt_of_not_ge hp_lt_zlo); (have hp_le_q := Nat.minFac_le_of_dvd hpp.two_le hp_dvd_aa); (have hq_lt_zlo : (aa.minFac:ℝ) < zlo := by (have : (aa.minFac:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp_le_q); linarith); (have hF0 : F aa = 0 := by dsimp only [F]; rw [if_neg]; intro h; linarith [h.1])
      have hLS0 : LS aa = 0 := by
        dsimp only [LS]; apply Finset.sum_eq_zero; intro l hl; dsimp only [Sset] at hl; rw [mem_filter] at hl; obtain ⟨hlpf, hllo, hlhi⟩ := hl; (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hldvd : l ∣ aa := (Nat.mem_primeFactors.mp hlpf).2.1); (have hl_pos : 0 < l := hlp.pos); (have hmul : aa / l * l = aa := Nat.div_mul_cancel hldvd); (have hp_ne_l : p ≠ l := by intro h; subst l; linarith [hllo])
        have hp_dvd_l : ¬ p ∣ l := by
          intro h; (have := (Nat.dvd_prime hlp).mp h); rcases this with h1 | h1
          · exact hpp.ne_one h1
          · exact hp_ne_l h1
        have hp_dvd_m : p ∣ aa / l := by
          (have hpa : p ∣ aa / l * l := by rwa [hmul]); rcases (hpp.dvd_mul).mp hpa with h | h
          · exact h
          · exact absurd h hp_dvd_l
        (have hm_notR : ¬ RP (aa / l) := by intro hR'; exact hp_lt_zlo (hR' p hpp hp_dvd_m)); dsimp only [vC]; rw [if_neg]; intro h; exact hm_notR h.1
      rw [hF0, hLS0]; rw [if_neg (fun h => hR h.1)]; simp
  by_cases ha1 : a = 1
  · subst a
    (have hF1 : F 1 = 0 := by dsimp only [F]; (have hmin1 : Nat.minFac 1 = 1 := Nat.minFac_eq_one_iff.mpr rfl); rw [hmin1]; rw [if_neg]; intro h; (have h1R : ((1:ℕ):ℝ) = (1:ℝ) := by norm_num); rw [h1R] at h; linarith [h.1]); (have hS1 : Sset 1 = ∅ := by dsimp only [Sset]; rw [Nat.primeFactors_one]; simp); (have hLS1 : LS 1 = 0 := by dsimp only [LS]; rw [hS1]; simp)
    have hExc1 : ¬ Exc 1 := by
      intro h; dsimp only [Exc] at h; rcases h.2 with ⟨l, hl, _⟩ | ⟨l, hl, _⟩
      · rw [hS1] at hl; simp at hl
      · rw [hS1] at hl; simp at hl
    rw [hF1, hLS1, if_neg hExc1]; simp
  · exact hmain a ha_pos ha1 ha_2Y
private lemma sum_primeFactors_swap_k7q2 (S0 : Finset ℕ) (vC : ℕ → ℝ) (n : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hpos : ∀ a ∈ S0, 0 < a) (hle : ∀ a ∈ S0, a ≤ n) :
    (∑ a ∈ S0, ∑ l ∈ a.primeFactors.filter Q, vC (a / l)) =
      ∑ l ∈ (range (n + 1)).filter (fun l => l.Prime ∧ Q l),
        ∑ a ∈ S0, if l ∣ a then vC (a / l) else 0 := by
  have hinner : ∀ a ∈ S0, (∑ l ∈ a.primeFactors.filter Q, vC (a / l)) = ∑ l ∈ range (n + 1), if l.Prime ∧ Q l ∧ l ∣ a then vC (a / l) else 0 := by
    intro a ha
    have hfilt : a.primeFactors.filter Q = (range (n + 1)).filter (fun l => l.Prime ∧ Q l ∧ l ∣ a) := by
      ext l; rw [mem_filter, mem_filter, mem_range, Nat.mem_primeFactors]; constructor
      · rintro ⟨⟨hp, hdvd, _⟩, hQ⟩; (have hl_le : l ≤ a := Nat.le_of_dvd (hpos a ha) hdvd); (have han : a ≤ n := hle a ha); exact ⟨by omega, hp, hQ, hdvd⟩
      · rintro ⟨_, hp, hQ, hdvd⟩; exact ⟨⟨hp, hdvd, by have := hpos a ha; omega⟩, hQ⟩
    rw [hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl hinner]; rw [Finset.sum_comm]; rw [Finset.sum_filter (s := range (n + 1)) (p := fun l => l.Prime ∧ Q l) (f := fun l => ∑ a ∈ S0, if l ∣ a then vC (a / l) else 0)]; apply Finset.sum_congr rfl; intro l hl; by_cases hP : l.Prime ∧ Q l
  · rw [if_pos hP]
    apply Finset.sum_congr rfl; intro a ha; by_cases hdvd : l ∣ a
    · rw [if_pos ⟨hP.1, hP.2, hdvd⟩, if_pos hdvd]
    · rw [if_neg (fun h => hdvd h.2.2), if_neg hdvd]
  · rw [if_neg hP]; apply Finset.sum_eq_zero; intro a ha; rw [if_neg]; intro h; exact hP ⟨h.1, h.2.1⟩
private lemma card_multiples_le_k7q2 (s : Finset ℕ) (M : ℕ) (d : ℕ) (hd : 0 < d)
    (hs : ∀ a ∈ s, a ≤ M) :
    (s.filter (fun a => d ∣ a)).card ≤ M / d + 1 := by
  (have hmap : ∀ a ∈ s.filter (fun a => d ∣ a), a / d ∈ range (M / d + 1) := by intro a ha; rw [mem_filter] at ha; rw [mem_range]; (have hle : a / d ≤ M / d := Nat.div_le_div_right (hs a ha.1)); omega); (have hinj : Set.InjOn (fun a => a / d) ↑(s.filter (fun a => d ∣ a)) := by intro a1 ha1 a2 ha2 heq; change a1 ∈ s.filter (fun a => d ∣ a) at ha1; change a2 ∈ s.filter (fun a => d ∣ a) at ha2; rw [mem_filter] at ha1 ha2; (have h1 : a1 / d * d = a1 := Nat.div_mul_cancel ha1.2); (have h2 : a2 / d * d = a2 := Nat.div_mul_cancel ha2.2); change a1 / d = a2 / d at heq; rw [← h1, ← h2, heq]); (have hc := Finset.card_le_card_of_injOn (fun a => a / d) hmap hinj); simpa using hc
private lemma log_primeFactors_card_le_k7q2 (Y : ℝ) (a : ℕ) (ha_pos : 0 < a)
    (ha_le : (a:ℝ) ≤ 2 * Y) :
    ((a.primeFactors.card : ℕ) : ℝ) ≤ Real.log (2 * Y) / Real.log 2 := by
  (have hprod_dvd := Nat.prod_primeFactors_dvd a); (have hprod_le_a : ∏ p ∈ a.primeFactors, p ≤ a := Nat.le_of_dvd ha_pos hprod_dvd); (have htwo_le : (2 : ℕ) ^ a.primeFactors.card ≤ ∏ p ∈ a.primeFactors, p := by rw [← Finset.prod_const]; apply Finset.prod_le_prod; intro p hp; exact (Nat.prime_of_mem_primeFactors hp).two_le); (have hpow_le : (2 : ℕ) ^ a.primeFactors.card ≤ a := le_trans htwo_le hprod_le_a); (have hpow_leR : ((2 : ℕ) ^ a.primeFactors.card : ℝ) ≤ (2 : ℝ) * Y := by (have : ((2:ℕ)^a.primeFactors.card : ℝ) ≤ (a:ℝ) := by exact_mod_cast hpow_le); linarith); (have hpospow : (0:ℝ) < ((2:ℕ)^a.primeFactors.card : ℝ) := by exact_mod_cast pow_pos (by norm_num : (0:ℕ) < 2) _); (have hlog := Real.log_le_log hpospow hpow_leR); (have hpow_cast : ((2:ℕ)^a.primeFactors.card : ℝ) = (2:ℝ) ^ a.primeFactors.card := by norm_cast); rw [hpow_cast, Real.log_pow] at hlog; (have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)); (have h2Ypos : 0 < 2 * Y := by (have haR : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha_pos); linarith); rw [Real.log_mul (by norm_num) (by linarith)] at hlog; rw [Real.log_mul (by norm_num) (by linarith)]; rw [le_div_iff₀ hlog2pos]; (have hcast : ((a.primeFactors.card : ℕ) : ℝ) * Real.log 2 = (a.primeFactors.card : ℝ) * Real.log 2 := by norm_cast); linarith [hlog]
private lemma sourceSet_false_mem_k7q2 (N Y : ℝ) (n d a : ℕ) :
    a ∈ sourceSet false N Y n d ↔
      d ∣ a ∧ 1 ≤ a ∧ a ≤ n ∧ (n - a).Prime ∧
        N - Y < ((n - a : ℕ) : ℝ) ∧ ((n - a : ℕ) : ℝ) ≤ N := by
  unfold sourceSet; simp only [Bool.false_eq_true, if_false, mem_filter, mem_Icc]; tauto
private lemma delta_le_eight_135_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) : delta ε ≤ 8 / 135 := by
  (have hε0' : ε < (8 / 135 : ℝ) ^ 3 := by (have h : (16 / 135 : ℝ) ^ 3 / 8 = (8 / 135 : ℝ) ^ 3 := by norm_num); linarith); unfold delta; (have h1 := Real.rpow_le_rpow hε.le hε0'.le (by norm_num : (0:ℝ) ≤ 1/3)); (have heq : ((8 / 135 : ℝ) ^ 3) ^ (1/3 : ℝ) = 8 / 135 := by rw [← Real.rpow_natCast (8 / 135 : ℝ) 3, ← Real.rpow_mul (by positivity)]; norm_num); rwa [heq] at h1
private lemma scale_lower_k7q2 (ε N Y : ℝ) (n : ℕ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hY : Y = localization N ε) (hN2 : 2 ≤ N) (hn : n ∈ window N ε) :
    (1 / 2 : ℝ) * ((n:ℝ) / (Nat.totient n : ℝ)) * Y / (Real.log N)^2 ≤ scale N Y n := by
  (have hNpos : 0 < N := by linarith); (have hN1 : 1 < N := by linarith); (have hYpos : 0 < Y := by rw [hY]; unfold localization; exact Real.rpow_pos_of_pos hNpos _); (have hY1 : 1 < Y := by rw [hY]; unfold localization; exact Real.one_lt_rpow hN1 (by linarith)); (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogY_eq : Real.log Y = (7/12 + ε) * Real.log N := by rw [hY]; unfold localization; rw [Real.log_rpow hNpos]); (have hlogY_pos : 0 < Real.log Y := by rw [hlogY_eq]; nlinarith); (have hlogY_le : Real.log Y ≤ Real.log N := by rw [hlogY_eq]; nlinarith); unfold window at hn; obtain ⟨hnIoc, hnEven⟩ := mem_filter.mp hn; obtain ⟨hfloor_lt, _⟩ := mem_Ioc.mp hnIoc; (have hnpos : 0 < n := by (have h1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N); (have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ (n:ℝ) := by (have : ⌊N⌋₊ + 1 ≤ n := by omega); exact_mod_cast this); (have hNposR : (0:ℝ) < N := by linarith); (have : (0:ℝ) < (n:ℝ) := by linarith); exact_mod_cast this); (have hsing := singular_ge_half_totient_k7q2 n hnEven hnpos); (have hratio_nonneg : 0 ≤ (n:ℝ) / (Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr hnpos).le); (have hY_nonneg : 0 ≤ Y := hYpos.le); (have hA_nonneg : 0 ≤ (1/2 : ℝ) * ((n:ℝ) / (Nat.totient n : ℝ)) * Y := by positivity); (have hden_pos : 0 < Real.log Y * Real.log N := mul_pos hlogY_pos hlogNpos); (have hden_le : Real.log Y * Real.log N ≤ (Real.log N)^2 := by nlinarith); (have hnum : (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y ≤ singular n * Y := by (have := mul_le_mul_of_nonneg_right hsing hY_nonneg); linarith); (have h1 : (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 ≤ (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y * Real.log N) := by apply div_le_div_of_nonneg_left hA_nonneg hden_pos hden_le)
  have h2 : (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y * Real.log N) ≤
      singular n * Y / (Real.log Y * Real.log N) :=
    div_le_div_of_nonneg_right hnum hden_pos.le
  unfold scale; exact h1.trans h2
private lemma e2_algebra_k7q2 (A b C L r Y δ lam : ℝ)
    (hδ : δ ≠ 0) (hlam : lam ≠ 0) (hC : C ≠ 0) (hY : b * L = Y) :
    (A * b / (((16:ℝ)/135) * lam)) * (C * L * r / (δ * lam)^2) =
      (A * (135 / 16 : ℝ) * C / δ^2) * r * Y / lam^3 := by
  rw [← hY]; field_simp [hδ, hlam, hC]
private lemma cancel_sq_div_k7q2 (a x b L : ℝ) (hL : L ≠ 0) :
    (a * L^2 * (1 / b)) * (x / L^2) = a * x / b := by
  field_simp [hL]
private lemma mul_sq_cancel_k7q2 (a x L : ℝ) (hL : L ≠ 0) :
    (a * L^2 * x) * (1 / L^2) = a * x := by
  field_simp [hL]
private lemma h8_rewrite_k7q2 (D r Y L : ℝ) (hL : L ≠ 0) :
    D * r * Y * (8 / L^3) = (8 * D / L) * (r * Y / L^2) := by
  field_simp [hL]
private lemma vC_bounds_k7q2 (ε Y : ℝ) (hε : 0 < ε) (hY1 : 1 < Y)
    (hYlarge : (2:ℝ)^15 < Y) :
    let zlo : ℝ := Y ^ delta ε
    let zhi : ℝ := Y ^ (16 / 135 : ℝ)
    let L0 : ℝ := Y ^ (119 / 135 : ℝ)
    let U : ℝ := Y ^ (1 - delta ε)
    let gM : ℕ → ℕ := fun m =>
      ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
    let Sset : ℕ → Finset ℕ := fun m =>
      m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
    let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
    let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
    let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
    let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
    ∀ m : ℕ, 0 ≤ vC m ∧ vC m ≤ 28 := by
  intro zlo zhi L0 U gM Sset RP InI theta vC m; (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hL0gt1 : 1 < L0 := by dsimp only [L0]; exact Real.one_lt_rpow hY1 (by norm_num)); (have hU_le_Y : U ≤ Y := by dsimp only [U]; (have h := Real.rpow_le_rpow_of_exponent_le hY1.le (show (1:ℝ) - delta ε ≤ 1 by linarith)); simpa [Real.rpow_one] using h); (have hcard_nonneg : (0:ℝ) ≤ ((Sset m).card : ℝ) := Nat.cast_nonneg _); (have htheta_nonneg : 0 ≤ theta m := by dsimp only [theta]; apply one_div_nonneg.mpr; linarith); (have htheta_le1 : theta m ≤ 1 := by dsimp only [theta]; rw [div_le_one (by linarith : (0:ℝ) < ((Sset m).card : ℝ) + 1)]; linarith); dsimp only [vC]; split_ifs with hcond
  · have hm1 : 1 ≤ m := by (have hgt : (1:ℝ) < (m:ℝ) := lt_trans hL0gt1 hcond.2.1); exact_mod_cast hgt.le
    (have hm2 : (m:ℝ) ≤ 2 * Y := by (have h1 : (m:ℝ) ≤ 2 * U := hcond.2.2); linarith); (have hg := gMult_le_k7q2 Y m hm1 hm2 hYlarge); (have hgR : (gM m : ℝ) ≤ 28 := by dsimp only [gM]; exact_mod_cast hg); (have hg_nonneg : (0:ℝ) ≤ (gM m : ℝ) := Nat.cast_nonneg _); constructor
    · exact mul_nonneg hg_nonneg htheta_nonneg
    · calc (gM m : ℝ) * theta m ≤ (28:ℝ) * 1 :=
            mul_le_mul hgR htheta_le1 htheta_nonneg (by norm_num)
        _ = 28 := by norm_num
  · exact ⟨le_refl 0, by norm_num⟩
private lemma card_Ioc_real_le_k7q2 (s : Finset ℕ) (Y A : ℝ) (hY0 : 0 ≤ Y) (hA0 : 0 ≤ A)
    (h : ∀ a ∈ s, Y < (a:ℝ) ∧ (a:ℝ) ≤ Y + A) : (s.card : ℝ) ≤ A + 2 := by
  (let K : ℕ := ⌊Y⌋₊); (let N : ℕ := ⌊A⌋₊ + 2); (have hKle_aux : ∀ a ∈ s, K ≤ a := by intro a ha; (have hha := h a ha); (have hKleR : (K:ℝ) ≤ Y := Nat.floor_le hY0); (have h2R : (K:ℝ) < (a:ℝ) := lt_of_le_of_lt hKleR hha.1); (have h3 : K < a := by exact_mod_cast h2R); omega); (have hmap : ∀ a ∈ s, a - K ∈ range N := by intro a ha; (have hha := h a ha); (have hKle := hKle_aux a ha); (have hYltK : Y < (K:ℝ) + 1 := Nat.lt_floor_add_one Y); (have hA_floor : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A); (have ha_lt : (a:ℝ) < (K:ℝ) + 1 + A := by linarith [hha.2, hYltK]); rw [mem_range]; (have hcast : ((a - K : ℕ) : ℝ) = (a:ℝ) - (K:ℝ) := Nat.cast_sub hKle); (have hNat : (a - K : ℕ) < ⌊A⌋₊ + 2 := by (have hreal : ((a - K : ℕ) : ℝ) < (⌊A⌋₊ : ℝ) + 2 := by rw [hcast]; linarith [ha_lt, hA_floor]); exact_mod_cast hreal); simpa [N] using hNat); (have hinj : Set.InjOn (fun a => a - K) ↑s := by intro a1 ha1 a2 ha2 heq; (have hKle1 := hKle_aux a1 ha1); (have hKle2 := hKle_aux a2 ha2); change a1 - K = a2 - K at heq; omega); (have hc := Finset.card_le_card_of_injOn (fun a => a - K) hmap hinj); (have hN : (N:ℝ) = (⌊A⌋₊ : ℝ) + 2 := by dsimp [N]; push_cast; ring); (have hcN : s.card ≤ N := by simpa using hc); (have hcR : (s.card : ℝ) ≤ (N:ℝ) := by exact_mod_cast hcN); rw [hN] at hcR; (have hfloor : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA0); linarith
private lemma sourceSet_true_mem_k7q2 (N Y : ℝ) (n d a : ℕ) :
    a ∈ sourceSet true N Y n d ↔ d ∣ a ∧ 1 ≤ a ∧ a ≤ n ∧
      Y < (a:ℝ) ∧ (a:ℝ) ≤ 2 * Y := by
  unfold sourceSet; simp only [if_true, mem_filter, mem_Icc]; tauto
private theorem excess_A_bound_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) :
    ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
      let Y : ℝ := localization N ε
      let zlo : ℝ := Y ^ delta ε
      let zhi : ℝ := Y ^ (16 / 135 : ℝ)
      let L0 : ℝ := Y ^ (119 / 135 : ℝ)
      let U : ℝ := Y ^ (1 - delta ε)
      let gM : ℕ → ℕ := fun m =>
        ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
      let Sset : ℕ → Finset ℕ := fun m =>
        m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
      let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
      let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
      let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
      let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
      let F : ℕ → ℝ := fun a => if zlo ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < zhi then (gM a : ℝ) else 0
      let LS : ℕ → ℝ := fun a => ∑ l ∈ Sset a, vC (a / l)
      |∑ a ∈ sourceSet false N Y n 1, (F a - LS a)| ≤ 0.00000001 * scale N Y n := by
  obtain ⟨C1,x1,hC1,hx1,hbs1⟩ := rough_sieve1_k7q2; obtain ⟨C2,X2,hC2,hX2,hbs2⟩ := rough_sieve2_k7q2; (have hεsmall : ε ≤ 1/1000 := by (have hc : (16/135:ℝ)^3/8 ≤ 1/1000 := by norm_num); linarith); obtain ⟨T0,hT0⟩ := window_threshold_k7q2 ε hε hεsmall
  have hW : ∀ᶠ N : ℝ in Filter.atTop, (2 ≤ N ∧ 2 * localization N ε + windowLength N ε ≤ N ∧
      1 < localization N ε ∧ 16 ≤ Real.log N ∧ windowLength N ε ≤ localization N ε) :=
    Filter.eventually_atTop.mpr ⟨T0, hT0⟩
  (have hLogHuge : ∀ᶠ N : ℝ in Filter.atTop, (10:ℝ)^6 ≤ Real.log N := by rw [Filter.eventually_atTop]; refine ⟨Real.exp ((10:ℝ)^6), fun N hN => ?_⟩; (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h); (have hcYpos : 0 < 7/12 + ε := by linarith); (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hδcut8 := delta_le_eight_135_k7q2 ε hε hε0); (have hPowZlo : ∀ᶠ N : ℝ in Filter.atTop, (100:ℝ) * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * delta ε) := eventually_pow_le_k7q2 0 ((7/12+ε)*delta ε) 100 1 (by norm_num) (by norm_num) (by nlinarith)); (have hPowZloN : ∀ᶠ N : ℝ in Filter.atTop, (2:ℝ) * N^((7/12+ε)*delta ε) ≤ 1 * N^(1:ℝ) := eventually_pow_le_k7q2 ((7/12+ε)*delta ε) 1 2 1 (by norm_num) (by norm_num) (by nlinarith))
  have hPowZhiN : ∀ᶠ N : ℝ in Filter.atTop,
      (2:ℝ) * N^((7/12+ε)*(16/135)) ≤ 1 * N^(1:ℝ) :=
    eventually_pow_le_k7q2 ((7/12+ε)*(16/135)) 1 2 1 (by norm_num) (by norm_num) (by nlinarith)
  have hPowX2L0 : ∀ᶠ N : ℝ in Filter.atTop, X2 * N^(0:ℝ) ≤ 1 * N^((7/12+ε)*(119/135)) := eventually_pow_le_k7q2 0 ((7/12+ε)*(119/135)) X2 1 (by linarith) (by norm_num) (by nlinarith)
  set Cpi : ℝ := 2 * Real.log 4 + 4 with hCpi_def
  have hCpi_pos : 0 < Cpi := by rw [hCpi_def]; (have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)); linarith
  set Dout : ℝ := 28 * Cpi * (135/16) * C2 / (delta ε)^2 with hDout_def
  have hT1 : ∀ᶠ N : ℝ in Filter.atTop,
      224 * (Real.log N)^2 * N^(-((7/12+ε)*delta ε)) ≤ (1/1000000000 : ℝ) * N^(0:ℝ) :=
    eventually_log_pow_mul_pow_le_k7q2 2 (by norm_num) (-((7/12+ε)*delta ε)) 0 224 (1/1000000000)
      (by norm_num) (by norm_num) (by nlinarith)
  have hT2 : ∀ᶠ N : ℝ in Filter.atTop,
      28 * (Real.log N)^2 * N^((7/12+ε)*(16/135)) ≤ (1/1000000000 : ℝ) * N^((7/12+ε)) :=
    eventually_log_pow_mul_pow_le_k7q2 2 (by norm_num) ((7/12+ε)*(16/135)) (7/12+ε) 28 (1/1000000000)
      (by norm_num) (by norm_num) (by nlinarith)
  have hT3 : ∀ᶠ N : ℝ in Filter.atTop,
      28 * (Real.log N)^2 * N^(0:ℝ) ≤ (1/10000000000 : ℝ) * N^((7/12+ε)) :=
    eventually_log_pow_mul_pow_le_k7q2 2 (by norm_num) 0 (7/12+ε) 28 (1/10000000000)
      (by norm_num) (by norm_num) (by nlinarith)
  have hDout_pos : 0 < Dout := by
    rw [hDout_def]; apply div_pos
    · exact mul_pos (mul_pos (mul_pos (by norm_num) hCpi_pos) (by norm_num)) hC2
    · exact pow_pos hδpos 2
  have hT4 : ∀ᶠ N : ℝ in Filter.atTop, 8 * Dout / (Real.log N)^1 ≤ (1/1000000000 : ℝ) := by (have h := eventually_div_log_pow_le_k7q2 1 (by norm_num) (8 * Dout) (1/1000000000) (by positivity) (by norm_num)); simpa using h
  have hEv : ∀ᶠ N : ℝ in Filter.atTop, ∀ n ∈ window N ε, let Y : ℝ := localization N ε; let zlo : ℝ := Y ^ delta ε; let zhi : ℝ := Y ^ (16 / 135 : ℝ); let L0 : ℝ := Y ^ (119 / 135 : ℝ); let U : ℝ := Y ^ (1 - delta ε); let gM : ℕ → ℕ := fun m => ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card; let Sset : ℕ → Finset ℕ := fun m => m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi); let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ); let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U; let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1); let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0; let F : ℕ → ℝ := fun a => if zlo ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < zhi then (gM a : ℝ) else 0; let LS : ℕ → ℝ := fun a => ∑ l ∈ Sset a, vC (a / l); |∑ a ∈ sourceSet false N Y n 1, (F a - LS a)| ≤ 0.00000001 * scale N Y n := by
    filter_upwards [hW, hLogHuge, hPowZlo, hPowZloN, hPowZhiN, hPowX2L0, hT1, hT2, hT3, hT4] with N hW hLogHuge hPowZlo hPowZloN hPowZhiN hPowX2L0 hT1 hT2 hT3 hT4; intro n hn; intro Y zlo zhi L0 U gM Sset RP InI theta vC F LS; rcases hW with ⟨hN2, hsmallN, hY1raw, hlog16, hAYraw⟩; (have hYdef : Y = localization N ε := rfl); (have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hN2); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < Y := by simpa [hYdef] using hY1raw); (have hAY : windowLength N ε ≤ Y := by simpa [hYdef] using hAYraw); (have hsmallN' : 2 * Y + windowLength N ε ≤ N := by (have h := hsmallN); rw [← hYdef] at h; exact h); (have hApos : 0 < windowLength N ε := by unfold windowLength; exact Real.rpow_pos_of_pos hNpos _); (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hYlarge : (2:ℝ)^15 < Y := by (have hExpN : N ^ (1/4:ℝ) = Real.exp ((Real.log N)/4) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf); (have hY_ge : N ^ (1/4:ℝ) ≤ Y := by rw [hYdef]; unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hExp : Real.exp 250000 ≤ N ^ (1/4:ℝ) := by rw [hExpN]; apply Real.exp_le_exp.mpr; linarith); (have hbig : (2:ℝ)^15 < Real.exp 250000 := by (have := Real.add_one_le_exp 250000); (have hnum : (2:ℝ)^15 < 250001 := by norm_num); linarith); linarith); (have hzlo_ge100 : 100 ≤ zlo := by (have h := hPowZlo); simp only [Real.rpow_zero, mul_one] at h; (have hEq : N ^ ((7/12+ε)*delta ε) = zlo := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rw [hEq] at h; simpa using h); (have hzlo_gt2 : 2 < zlo := by linarith); (have h2zlo_le_N : 2 * zlo ≤ N := by (have h := hPowZloN); simp only [Real.rpow_one, mul_one] at h; (have hEq : N ^ ((7/12+ε)*delta ε) = zlo := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rw [hEq] at h; simpa using h); (have hX2_le_L0 : X2 ≤ L0 := by (have h := hPowX2L0); simp only [Real.rpow_zero, mul_one, one_mul] at h; (have hEq : N ^ ((7/12+ε)*(119/135)) = L0 := by dsimp only [L0]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rw [hEq] at h; simpa using h); (have h2YltN : 2 * Y < N := by linarith); (have hNY_ge_zlo : zlo ≤ N - Y := by linarith); (have h2zhi_le_N : 2 * zhi ≤ N := by (have h := hPowZhiN); simp only [Real.rpow_one, mul_one] at h; (have hEq : N ^ ((7/12+ε)*(16/135)) = zhi := by dsimp only [zhi]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rw [hEq] at h; simpa using h); (have hzhi_le_NY : zhi ≤ N - Y := by linarith); (have hL0pos : 0 < L0 := by dsimp [L0]; exact Real.rpow_pos_of_pos hYpos _); (have hzlo_pos : 0 < zlo := by linarith); (have hzhi_pos : 0 < zhi := by dsimp only [zhi]; exact Real.rpow_pos_of_pos hYpos _); (have hUpos : 0 < U := by dsimp [U]; exact Real.rpow_pos_of_pos hYpos _); (have hzlo_mul_U : zlo * U = Y := by dsimp only [zlo, U]; rw [← Real.rpow_add hYpos]; norm_num); unfold window at hn; obtain ⟨hnIoc, hnEven⟩ := mem_filter.mp hn; obtain ⟨hfloorN_lt, hn_le_floor⟩ := mem_Ioc.mp hnIoc; (have hn_le : (n:ℝ) ≤ N + windowLength N ε := by (have h1 : (n:ℝ) ≤ (⌊N + windowLength N ε⌋₊ : ℝ) := by exact_mod_cast hn_le_floor); (have h2 : (⌊N + windowLength N ε⌋₊ : ℝ) ≤ N + windowLength N ε := Nat.floor_le (by linarith)); linarith); (have hN_lt_n : N < (n:ℝ) := by (have h1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N); (have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ (n:ℝ) := by (have : ⌊N⌋₊ + 1 ≤ n := by omega); exact_mod_cast this); linarith); (have hS0A_le2Y : ∀ a ∈ sourceSet false N Y n 1, (a:ℝ) ≤ 2 * Y := by intro a ha; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; (have hna_eq : ((n - a : ℕ) : ℝ) = (n:ℝ) - (a:ℝ) := Nat.cast_sub hle_n); (have h1 : N - Y < (n:ℝ) - (a:ℝ) := by have := hlow; rwa [hna_eq] at this); (have ha_lt : (a:ℝ) < windowLength N ε + Y := by linarith); (have hA_le_Y : windowLength N ε ≤ Y := hAY); linarith); (have hS0A_le_floor : ∀ a ∈ sourceSet false N Y n 1, a ≤ ⌊2 * Y⌋₊ := by intro a ha; exact Nat.le_floor (hS0A_le2Y a ha)); (let S0A : Finset ℕ := sourceSet false N Y n 1); (let Ec : ℕ → Prop := fun a => RP a ∧ ((∃ l ∈ Sset a, l * l ∣ a) ∨ (∃ l ∈ Sset a, ¬ InI (a / l)))); (have hS0A_le := hS0A_le_floor); (have hPerA : ∀ a ∈ S0A, |F a - LS a| ≤ 28 * (if Ec a then (1:ℝ) else 0) := by intro a ha; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; (have ha2Y : (a:ℝ) ≤ 2 * Y := hS0A_le2Y a ha); (have hpa := perA_defect_k7q2 ε Y hε hY1 hYlarge hδpos (le_trans hδcut8 (by norm_num)) a (by omega) ha2Y); (have htarget : |F a - LS a| ≤ 28 * (if Ec a then (1:ℝ) else 0) := by simpa only [Ec, Sset, RP, InI, theta, vC, F, LS, gM, zlo, zhi, L0, U] using hpa); exact htarget)
    have hsum_le : |∑ a ∈ S0A, (F a - LS a)| ≤ 28 * ((S0A.filter Ec).card : ℝ) := by
      (have habs := Finset.abs_sum_le_sum_abs (fun a => F a - LS a) S0A); (have h1 : ∑ a ∈ S0A, |F a - LS a| ≤ ∑ a ∈ S0A, 28 * (if Ec a then (1:ℝ) else 0) := Finset.sum_le_sum (fun a ha => hPerA a ha))
      calc |∑ a ∈ S0A, (F a - LS a)|
          ≤ ∑ a ∈ S0A, |F a - LS a| := habs
        _ ≤ ∑ a ∈ S0A, 28 * (if Ec a then (1:ℝ) else 0) := h1
        _ = 28 * ∑ a ∈ S0A, (if Ec a then (1:ℝ) else 0) := by rw [Finset.mul_sum]
        _ = 28 * ((S0A.filter Ec).card : ℝ) := by rw [Finset.sum_boole]
    (let E1 : Finset ℕ := S0A.filter (fun a => ∃ l ∈ Sset a, l * l ∣ a)); (let E2 : Finset ℕ := S0A.filter (fun a => RP a ∧ ∃ l ∈ Sset a, ¬ InI (a / l)))
    have hsplit_card : ((S0A.filter Ec).card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by
      have hsub : S0A.filter Ec ⊆ E1 ∪ E2 := by
        intro a ha; rw [mem_filter] at ha; rcases ha with ⟨haS, hRP, hsq | hout⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨haS, hsq⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨haS, hRP, hout⟩)
      (have hc : (S0A.filter Ec).card ≤ E1.card + E2.card := (Finset.card_le_card hsub).trans (Finset.card_union_le E1 E2)); exact_mod_cast hc
    (let M2 : ℕ := ⌊2 * Y⌋₊); (let PS : Finset ℕ := (range (⌊zhi⌋₊ + 1)).filter (fun l => l.Prime ∧ zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)); (have hSset_to_PS : ∀ a ∈ S0A, ∀ l ∈ Sset a, l ∈ PS := by intro a ha l hl; dsimp only [Sset] at hl; rw [mem_filter] at hl; obtain ⟨hlpf, hllo, hlhi⟩ := hl; (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hlrange : l < ⌊zhi⌋₊ + 1 := by (have hle : l ≤ ⌊zhi⌋₊ := Nat.le_floor (le_of_lt hlhi)); omega); dsimp only [PS]; exact mem_filter.mpr ⟨mem_range.mpr hlrange, hlp, hllo, hlhi⟩)
    have hE1_bound : (E1.card : ℝ) ≤ 8 * Y / zlo + zhi + 1 := by
      (have hE1sub : E1 ⊆ PS.biUnion (fun l => S0A.filter (fun a => l * l ∣ a)) := by intro a ha; dsimp only [E1] at ha; rw [mem_filter] at ha; rcases ha with ⟨haS, l, hlS, hsq⟩; exact mem_biUnion.mpr ⟨l, hSset_to_PS a haS l hlS, mem_filter.mpr ⟨haS, hsq⟩⟩); (have hcard_union : E1.card ≤ ∑ l ∈ PS, (S0A.filter (fun a => l * l ∣ a)).card := (Finset.card_le_card hE1sub).trans Finset.card_biUnion_le); (have hterm : ∀ l ∈ PS, (((S0A.filter (fun a => l * l ∣ a)).card : ℕ) : ℝ) ≤ 2 * Y / (l:ℝ)^2 + 1 := by intro l hl; (have hlp : l.Prime := (mem_filter.mp hl).2.1); (have hllpos : 0 < l * l := Nat.mul_pos hlp.pos hlp.pos); (have hnat := card_multiples_le_k7q2 S0A M2 (l * l) hllpos (by intro a ha; exact hS0A_le a ha)); (have hcast : (((S0A.filter (fun a => l * l ∣ a)).card : ℕ) : ℝ) ≤ ((M2 / (l * l) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat); rw [Nat.cast_add, Nat.cast_one] at hcast; (have hdiv : ((M2 / (l * l) : ℕ) : ℝ) ≤ 2 * Y / (l:ℝ)^2 := by (have h1 : ((M2 / (l * l) : ℕ) : ℝ) ≤ (M2:ℝ) / ((l*l:ℕ):ℝ) := by simpa using Nat.cast_div_le (α := ℝ) (m := M2) (n := l * l)); (have hden : ((l * l : ℕ) : ℝ) = (l:ℝ)^2 := by push_cast; ring); rw [hden] at h1; (have hM2le : (M2:ℝ) ≤ 2 * Y := by dsimp only [M2]; exact Nat.floor_le (by linarith)); (have hdenpos : 0 < (l:ℝ)^2 := by (have hlRpos : (0:ℝ) < (l:ℝ) := by exact_mod_cast hlp.pos); exact pow_pos hlRpos 2); exact h1.trans (div_le_div_of_nonneg_right hM2le hdenpos.le)); linarith); (have hE1R : (E1.card : ℝ) ≤ ∑ l ∈ PS, (2 * Y / (l:ℝ)^2 + 1) := by (have hA : (E1.card : ℝ) ≤ ∑ l ∈ PS, (((S0A.filter (fun a => l * l ∣ a)).card : ℕ) : ℝ) := by exact_mod_cast hcard_union); refine hA.trans (Finset.sum_le_sum (fun l hl => hterm l hl)))
      have hsum_formula : (∑ l ∈ PS, (2 * Y / (l:ℝ)^2 + 1)) = 2 * Y * (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) + (PS.card : ℝ) := by
        rw [Finset.sum_add_distrib]; congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l hl; rw [div_eq_mul_one_div]
        · rw [Finset.sum_const, nsmul_eq_mul]; norm_num
      (have hN0_ge2 : 2 ≤ ⌊zlo⌋₊ := by (have h2z : (2:ℝ) ≤ zlo := le_trans (by norm_num : (2:ℝ) ≤ 100) hzlo_ge100); exact Nat.le_floor h2z); (have hsum_inv : (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) ≤ 2 / ((⌊zlo⌋₊ : ℕ) : ℝ) := by apply sum_inv_sq_le_k7q2 PS ⌊zlo⌋₊ hN0_ge2; intro l hl; (have hlo : zlo ≤ (l:ℝ) := (mem_filter.mp hl).2.2.1); (have hfloor_le : ((⌊zlo⌋₊ : ℕ) : ℝ) ≤ zlo := Nat.floor_le (by linarith [hzlo_pos])); exact_mod_cast (le_trans hfloor_le hlo)); (have hN0_half : zlo / 2 ≤ ((⌊zlo⌋₊ : ℕ) : ℝ) := by (have hle : ((⌊zlo⌋₊ : ℕ) : ℝ) ≤ zlo := Nat.floor_le (by linarith)); (have hlt : zlo < ((⌊zlo⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one zlo); linarith); (have hrec : 2 / ((⌊zlo⌋₊ : ℕ) : ℝ) ≤ 4 / zlo := by (have hposN : 0 < ((⌊zlo⌋₊ : ℕ) : ℝ) := by linarith); rw [div_le_div_iff₀ hposN hzlo_pos]; linarith [hN0_half]); (have hPScard : (PS.card : ℝ) ≤ zhi + 1 := by (have hsub_range : PS ⊆ range (⌊zhi⌋₊ + 1) := Finset.filter_subset _ _); (have hcardnat : PS.card ≤ ⌊zhi⌋₊ + 1 := (Finset.card_le_card hsub_range).trans (by simp)); (have hcast : (PS.card : ℝ) ≤ ((⌊zhi⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcardnat); rw [Nat.cast_add, Nat.cast_one] at hcast; (have hfloor : ((⌊zhi⌋₊ : ℕ) : ℝ) ≤ zhi := Nat.floor_le (by linarith)); linarith)
      calc (E1.card : ℝ)
          ≤ ∑ l ∈ PS, (2 * Y / (l:ℝ)^2 + 1) := hE1R
        _ = 2 * Y * (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) + (PS.card : ℝ) := hsum_formula
        _ ≤ 2 * Y * (4 / zlo) + (zhi + 1) := by
            have hsum_inv' : (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) ≤ 4 / zlo :=
              hsum_inv.trans hrec
            have hYnn : 0 ≤ 2 * Y := mul_nonneg (by norm_num) hYpos.le
            exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv' hYnn) hPScard
        _ = 8 * Y / zlo + zhi + 1 := by ring
    (have hzlo_pow8 : zlo ^ 8 ≤ L0 := by (have hpow : zlo ^ 8 = Y ^ (8 * delta ε) := by dsimp only [zlo]; rw [← Real.rpow_natCast (Y ^ delta ε) 8, ← Real.rpow_mul hYpos.le]; congr 1; ring); (have hexp : 8 * delta ε ≤ 119 / 135 := by (have h8 : 8 * delta ε ≤ 8 * (8 / 135 : ℝ) := mul_le_mul_of_nonneg_left hδcut8 (by norm_num)); (have h64 : 8 * (8 / 135 : ℝ) ≤ 119 / 135 := by norm_num); exact le_trans h8 h64); rw [hpow]; dsimp only [L0]; exact Real.rpow_le_rpow_of_exponent_le hY1.le hexp); (have hzlo_le_L0_eighth : zlo ≤ L0 ^ (1/8 : ℝ) := by (have hzloeq : (zlo ^ 8) ^ (1/8 : ℝ) = zlo := by rw [← Real.rpow_natCast zlo 8, ← Real.rpow_mul hzlo_pos.le]; norm_num); (have h := Real.rpow_le_rpow (pow_nonneg hzlo_pos.le 8) hzlo_pow8 (by norm_num : (0:ℝ) ≤ 1/8)); rwa [hzloeq] at h)
    have hE2_bound : (E2.card : ℝ) ≤ Dout / 28 * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by
      (let Rl : ℕ → Finset ℕ := fun l => (Icc 1 ⌊L0⌋₊).filter (fun k => RP k ∧ RP (n - l * k))); (let E2l : ℕ → Finset ℕ := fun l => S0A.filter (fun a => RP a ∧ l ∣ a ∧ ¬ InI (a / l))); (have hE2sub : E2 ⊆ PS.biUnion E2l := by intro a ha; dsimp only [E2] at ha; rw [mem_filter] at ha; rcases ha with ⟨haS, hRPa, l, hlS, hnotI⟩; (have hldvd : l ∣ a := by dsimp only [Sset] at hlS; rw [mem_filter] at hlS; exact (Nat.mem_primeFactors.mp hlS.1).2.1); exact mem_biUnion.mpr ⟨l, hSset_to_PS a haS l hlS, mem_filter.mpr ⟨haS, hRPa, hldvd, hnotI⟩⟩); (have hcard_E2union : E2.card ≤ ∑ l ∈ PS, (E2l l).card := (Finset.card_le_card hE2sub).trans Finset.card_biUnion_le); (have hlogzlo_eq : Real.log zlo = delta ε * Real.log Y := by dsimp only [zlo]; rw [Real.log_rpow hYpos]); (have hlogzhi_eq : Real.log zhi = (16/135 : ℝ) * Real.log Y := by dsimp only [zhi]; rw [Real.log_rpow hYpos]); (have hzhi_mul_L0 : zhi * L0 = Y := by dsimp only [zhi, L0]; rw [← Real.rpow_add hYpos]; norm_num)
      have hE2l_card : ∀ l ∈ PS, ((E2l l).card : ℝ) ≤ C2 * L0 * ((n:ℝ)/(Nat.totient n : ℝ)) / (delta ε * Real.log Y)^2 := by
        intro l hl; (have hlp : l.Prime := (mem_filter.mp hl).2.1); (have hllo : zlo ≤ (l:ℝ) := (mem_filter.mp hl).2.2.1); (have hlhi : (l:ℝ) < zhi := (mem_filter.mp hl).2.2.2); (have hlpos : 0 < l := hlp.pos); (have hlX : (l:ℝ) * L0 < (n:ℝ) := by (have h1 : (l:ℝ) * L0 < zhi * L0 := by apply mul_lt_mul_of_pos_right _ hL0pos; exact hlhi); rw [hzhi_mul_L0] at h1; linarith [hN_lt_n])
        have hmap_l : ∀ a ∈ E2l l, a / l ∈ Rl l := by
          intro a ha; dsimp only [E2l] at ha; rw [mem_filter] at ha; rcases ha with ⟨haS, hRPa, hldvd, hnotI⟩; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp haS); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; (have hapos : 0 < a := by omega); (have ha2Y : (a:ℝ) ≤ 2 * Y := hS0A_le2Y a haS); (have hmul : a / l * l = a := Nat.div_mul_cancel hldvd); (have hmpos : 0 < a / l := by by_contra h; (have h0 : a / l = 0 := Nat.eq_zero_of_not_pos h); rw [h0, zero_mul] at hmul; omega); (have hm_cast : ((a / l : ℕ) : ℝ) = (a:ℝ) / (l:ℝ) := by exact Nat.cast_div hldvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); (have hm_le2U : ((a / l : ℕ) : ℝ) ≤ 2 * U := by rw [hm_cast]; (have h1 : (a:ℝ) / (l:ℝ) ≤ (2 * Y) / zlo := by (have hnum : (a:ℝ) ≤ 2 * Y := ha2Y); (have hden : zlo ≤ (l:ℝ) := hllo); (have := div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * Y) hzlo_pos hden); exact (div_le_div_of_nonneg_right hnum (by exact_mod_cast hlpos.le)).trans this); (have h2 : (2 * Y) / zlo = 2 * U := by rw [← hzlo_mul_U]; field_simp [hzlo_pos.ne']); linarith); (have hm_le_L0 : ((a / l : ℕ) : ℝ) ≤ L0 := by by_contra h; (have hgt : L0 < ((a / l : ℕ) : ℝ) := lt_of_not_ge h); exact hnotI ⟨hgt, hm_le2U⟩); (have hmR : RP (a / l) := by intro p hp hpm; apply hRPa p hp; (have hpa : p ∣ a / l * l := dvd_mul_of_dvd_left hpm l); rwa [hmul] at hpa)
          have hna_rough : RP (n - l * (a / l)) := by
            intro p hp hpdvd; (have hrew : n - l * (a / l) = n - a := by rw [Nat.mul_comm l (a / l), hmul]); rw [hrew] at hpdvd
            have hpeq : p = n - a := by
              rcases (Nat.dvd_prime hnaP).mp hpdvd with h | h
              · exact absurd h hp.ne_one
              · exact h
            rw [hpeq]; linarith
          dsimp only [Rl]; rw [mem_filter, mem_Icc]; refine ⟨⟨by omega, Nat.le_floor hm_le_L0⟩, hmR, hna_rough⟩
        (have hcard_Rl : ((E2l l).card : ℝ) ≤ (Rl l).card := by (have hinj : Set.InjOn (fun a => a / l) ↑(E2l l) := by intro a1 ha1 a2 ha2 heq; change a1 ∈ E2l l at ha1; change a2 ∈ E2l l at ha2; dsimp only [E2l] at ha1 ha2; rw [mem_filter] at ha1 ha2; (have h1 : a1 / l * l = a1 := Nat.div_mul_cancel ha1.2.2.1); (have h2 : a2 / l * l = a2 := Nat.div_mul_cancel ha2.2.2.1); change a1 / l = a2 / l at heq; rw [← h1, ← h2, heq]); (have hc := Finset.card_le_card_of_injOn (fun a => a / l) (fun a ha => hmap_l a ha) hinj); exact_mod_cast hc); by_cases hzero : (E2l l).card = 0
        · rw [hzero]; (have hC2nn : 0 ≤ C2 := hC2.le); (have hL0nn : 0 ≤ L0 := hL0pos.le); (have h345 : 0 ≤ (135/16 : ℝ) := by norm_num); (have hprod : 0 ≤ C2 * L0 * ((n:ℝ)/(Nat.totient n : ℝ)) := by apply mul_nonneg (mul_nonneg hC2nn hL0nn); apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < n)).le); (have hdenpos : 0 < (delta ε * Real.log Y)^2 := by (have hlogYpos : 0 < Real.log Y := Real.log_pos hY1); exact sq_pos_of_pos (mul_pos hδpos hlogYpos)); simpa using div_nonneg hprod hdenpos.le
        · have hpos : 0 < (E2l l).card := Nat.pos_of_ne_zero hzero
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos; dsimp only [E2l] at ha; rw [mem_filter] at ha; rcases ha with ⟨haS, hRPa, hldvd, hnotI⟩; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp haS); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩
          have hnotdvd : ¬ l ∣ n := by
            intro hln; (have hldvd_na : l ∣ n - a := Nat.dvd_sub hln hldvd); rcases (Nat.dvd_prime hnaP).mp hldvd_na with h | h
            · exact hlp.ne_one h
            · have hlt : (l:ℝ) < ((n - a:ℕ):ℝ) := by (have : (l:ℝ) < zhi := hlhi); linarith [hzhi_le_NY, hlow]
              (have hEqR : (l:ℝ) = ((n - a:ℕ):ℝ) := by exact_mod_cast h); linarith
          (have hcop_l : l.Coprime n := (Nat.Prime.coprime_iff_not_dvd hlp).mpr hnotdvd); (have hRl_bound : ((Rl l).card : ℝ) ≤ C2 * L0 * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2 := by (have h := hbs2 L0 zlo l n hX2_le_L0 hzlo_gt2 hzlo_le_L0_eighth hlp hlX hcop_l hnEven); dsimp only [Rl] at h ⊢; exact h); (have hlog_rewrite : (Real.log zlo)^2 = (delta ε * Real.log Y)^2 := by rw [hlogzlo_eq]); rw [hlog_rewrite] at hRl_bound; exact hcard_Rl.trans hRl_bound
      (have hE2_union_real : (E2.card : ℝ) ≤ ∑ l ∈ PS, (C2 * L0 * ((n:ℝ)/(Nat.totient n : ℝ)) / (delta ε * Real.log Y)^2) := by (have hA : (E2.card : ℝ) ≤ ∑ l ∈ PS, ((E2l l).card : ℝ) := by exact_mod_cast hcard_E2union); refine hA.trans (Finset.sum_le_sum (fun l hl => hE2l_card l hl))); (have hPS_card_bound : (PS.card : ℝ) ≤ Cpi * zhi / Real.log zhi := by apply prime_interval_card_upper_k7q2 PS zhi (by linarith [hzlo_ge100, Real.one_lt_rpow hY1 (by positivity : (0:ℝ) < 16/135)]); intro l hl; (have hf := mem_filter.mp hl); exact ⟨hf.2.1, le_of_lt hf.2.2.2⟩); (have hlogzhi_pos : 0 < Real.log zhi := Real.log_pos (Real.one_lt_rpow hY1 (by norm_num))); (have hratio_nonneg : 0 ≤ (n:ℝ)/(Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < n)).le); (have hE2_sum : (E2.card : ℝ) ≤ (PS.card : ℝ) * (C2 * L0 * ((n:ℝ)/(Nat.totient n : ℝ)) / (delta ε * Real.log Y)^2) := by (have h := hE2_union_real); rw [Finset.sum_const, nsmul_eq_mul] at h; exact h)
      have hE2_final : (E2.card : ℝ) ≤ Dout / 28 * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by
        refine hE2_sum.trans ?_; (have h1 : (PS.card : ℝ) ≤ Cpi * zhi / (((16/135 : ℝ) * Real.log Y)) := by (have h := hPS_card_bound); rw [hlogzhi_eq] at h; exact h)
        calc (PS.card : ℝ) * (C2 * L0 * ((n:ℝ)/(Nat.totient n : ℝ)) / (delta ε * Real.log Y)^2)
            ≤ (Cpi * zhi / (((16/135 : ℝ) * Real.log Y))) *
                (C2 * L0 * ((n:ℝ)/(Nat.totient n : ℝ)) / (delta ε * Real.log Y)^2) := by
              apply mul_le_mul_of_nonneg_right h1
              apply div_nonneg _ (sq_nonneg _)
              apply mul_nonneg (mul_nonneg hC2.le hL0pos.le) hratio_nonneg
          _ = Dout / 28 * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by
              have hlogYpos : 0 < Real.log Y := Real.log_pos hY1
              have hAlg := e2_algebra_k7q2 Cpi zhi C2 L0 ((n:ℝ)/(Nat.totient n : ℝ)) Y
                (delta ε) (Real.log Y) hδpos.ne' hlogYpos.ne' hC2.ne' hzhi_mul_L0
              have hD28 : (28 * Cpi * (135/16) * C2 / (delta ε)^2) / 28 = Cpi * (135/16) * C2 / (delta ε)^2 := by ring
              rw [hDout_def, hD28]
              exact hAlg
      exact hE2_final
    have hE1_final : 28 * (E1.card : ℝ) ≤ 224 * Y / zlo + 28 * zhi + 28 := by
      have h := mul_le_mul_of_nonneg_left hE1_bound (by norm_num : (0:ℝ) ≤ 28)
      calc 28 * (E1.card : ℝ) ≤ 28 * (8 * Y / zlo + zhi + 1) := h
        _ = 224 * Y / zlo + 28 * zhi + 28 := by ring
    have hE2_err : 28 * (E2.card : ℝ) ≤ Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by
      have h := mul_le_mul_of_nonneg_left hE2_bound (by norm_num : (0:ℝ) ≤ 28)
      calc 28 * (E2.card : ℝ) ≤
            28 * (Dout / 28 * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3) := h
        _ = Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by ring
    have hTotal : |∑ a ∈ S0A, (F a - LS a)| ≤ 224 * Y / zlo + 28 * zhi + 28 + Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by
      calc |∑ a ∈ S0A, (F a - LS a)|
          ≤ 28 * ((S0A.filter Ec).card : ℝ) := hsum_le
        _ ≤ 28 * ((E1.card : ℝ) + (E2.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsplit_card (by norm_num)
        _ = 28 * (E1.card : ℝ) + 28 * (E2.card : ℝ) := by ring
        _ ≤ (224 * Y / zlo + 28 * zhi + 28) +
            Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 :=
            add_le_add hE1_final hE2_err
    (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogY_eq : Real.log Y = (7 / 12 + ε) * Real.log N := by rw [hYdef]; unfold localization; rw [Real.log_rpow hNpos]); (have hlogYpos : 0 < Real.log Y := Real.log_pos hY1); (have hcoef_ge : (1/2 : ℝ) ≤ 7/12 + ε := by (have h1 : (1/2 : ℝ) ≤ 7/12 := by norm_num); (have h2 : (7/12 : ℝ) ≤ 7/12 + ε := le_add_of_nonneg_right hε.le); exact le_trans h1 h2); (have hlogY_ge_half : Real.log N / 2 ≤ Real.log Y := by rw [hlogY_eq]; (have h := mul_le_mul_of_nonneg_right hcoef_ge hlogNpos.le); (have heq : ((1/2:ℝ) * Real.log N) = Real.log N / 2 := by ring); rw [heq] at h; exact h); (have hzlo_Npow : zlo = N ^ ((7/12+ε) * delta ε) := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hzhi_Npow : zhi = N ^ ((7/12+ε) * (16/135)) := by dsimp only [zhi]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hY_Npow : Y = N ^ (7/12+ε) := by rw [hYdef]; unfold localization; rfl); (have hzhi_L0_Npow? : True := trivial); (have hNpow_neg : N ^ (-((7/12+ε) * delta ε)) = 1 / zlo := by rw [Real.rpow_neg hNpos.le, hzlo_Npow, one_div]); (have hnpos : 0 < n := by (have h1 : (0:ℝ) < (n:ℝ) := lt_trans hNpos hN_lt_n); (have hnz : n ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1); exact Nat.pos_of_ne_zero hnz); (have hratio_ge1 : 1 ≤ (n:ℝ)/(Nat.totient n : ℝ) := by (have hle : (Nat.totient n : ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.totient_le n); (have hpos : 0 < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hnpos); rw [le_div_iff₀ hpos]; simpa using hle); (have hratio_nonneg : 0 ≤ (n:ℝ)/(Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr hnpos).le); (have hYposR : 0 ≤ Y := hYpos.le); (have hT1' : 224 * Y / zlo ≤ (1/1000000000 : ℝ) * Y / (Real.log N)^2 := by (have hh := hT1); rw [hNpow_neg] at hh; (have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Y / (Real.log N)^2)); (have hleft : (224 * (Real.log N)^2 * (1 / zlo)) * (Y / (Real.log N)^2) = 224 * Y / zlo := cancel_sq_div_k7q2 224 Y zlo (Real.log N) hlogNpos.ne'); (have hright : (1/1000000000 : ℝ) * N^(0:ℝ) * (Y / (Real.log N)^2) = (1/1000000000 : ℝ) * Y / (Real.log N)^2 := by rw [Real.rpow_zero]; ring); rwa [hleft, hright] at hmul); (have hT2' : 28 * zhi ≤ (1/1000000000 : ℝ) * Y / (Real.log N)^2 := by (have hh := hT2); rw [← hzhi_Npow, ← hY_Npow] at hh; (have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 / (Real.log N)^2)); (have hleft : (28 * (Real.log N)^2 * zhi) * (1 / (Real.log N)^2) = 28 * zhi := by (have heq : (28 * (Real.log N)^2 * zhi) = (28 * (Real.log N)^2 * zhi) := rfl); exact mul_sq_cancel_k7q2 28 zhi (Real.log N) hlogNpos.ne'); (have hright : ((1/1000000000 : ℝ) * Y) * (1 / (Real.log N)^2) = (1/1000000000 : ℝ) * Y / (Real.log N)^2 := by ring); rwa [hleft, hright] at hmul); (have hT3' : (28:ℝ) ≤ (1/10000000000 : ℝ) * Y / (Real.log N)^2 := by (have hh := hT3); rw [← hY_Npow] at hh; (have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 / (Real.log N)^2)); (have hleft : (28 * (Real.log N)^2 * N^(0:ℝ)) * (1 / (Real.log N)^2) = 28 := by rw [Real.rpow_zero]; (have := mul_sq_cancel_k7q2 28 1 (Real.log N) hlogNpos.ne'); simpa [mul_assoc] using this); (have hright : ((1/10000000000 : ℝ) * Y) * (1 / (Real.log N)^2) = (1/10000000000 : ℝ) * Y / (Real.log N)^2 := by ring); rwa [hleft, hright] at hmul)
    have hT4' : Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 ≤ (1/1000000000 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := by
      (have hh := hT4); (have hlam : 0 < Real.log Y := hlogYpos); (have hlogL3 : 0 < (Real.log N)^3 := pow_pos hlogNpos 3); (have h1 : (1 : ℝ) / (Real.log Y)^3 ≤ 8 / (Real.log N)^3 := by (have hcube : (Real.log N / 2)^3 ≤ (Real.log Y)^3 := pow_le_pow_left₀ (by linarith [hlogNpos]) hlogY_ge_half 3); (have hposL : 0 < (Real.log N)^3 := by positivity); (have hLe : (Real.log N / 2)^3 = (Real.log N)^3 / 8 := by ring); rw [hLe] at hcube; rw [div_le_div_iff₀ (pow_pos hlam 3) hlogL3]; nlinarith [hcube, hlogL3]); (have hmain : Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 = Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y * (1 / (Real.log Y)^3) := by ring); (have hstep : Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y * (1 / (Real.log Y)^3) ≤ Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y * (8 / (Real.log N)^3) := by apply mul_le_mul_of_nonneg_left h1; apply mul_nonneg (mul_nonneg hDout_pos.le hratio_nonneg) hYposR)
      have h8 : Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y * (8 / (Real.log N)^3) =
          (8 * Dout / Real.log N) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) :=
        h8_rewrite_k7q2 Dout ((n:ℝ)/(Nat.totient n : ℝ)) Y (Real.log N) hlogNpos.ne'
      (have hmul4 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2)); (have h8' : 8 * Dout / (Real.log N)^1 = 8 * Dout / Real.log N := by ring); rw [h8'] at hmul4; (have hRHS : ((1/1000000000 : ℝ)) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) = (1/1000000000 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := by ring); rw [hRHS] at hmul4
      calc Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3
          = Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y * (1 / (Real.log Y)^3) := hmain
        _ ≤ Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y * (8 / (Real.log N)^3) := hstep
        _ = (8 * Dout / Real.log N) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := h8
        _ ≤ (1/1000000000 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := hmul4
    have hsum_small : 224 * Y / zlo + 28 * zhi + 28 +
          Dout * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 ≤
        (1/1000000000 : ℝ) * Y / (Real.log N)^2 +
        (1/1000000000 : ℝ) * Y / (Real.log N)^2 +
        (1/10000000000 : ℝ) * Y / (Real.log N)^2 +
        (1/1000000000 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 :=
      add_le_add (add_le_add (add_le_add hT1' hT2') hT3') hT4'
    (have hscale_low0 := scale_lower_k7q2 ε N Y n hε (le_trans hεsmall (by norm_num)) hYdef hN2 hn); (have hscale_low' : (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 ≤ scale N Y n := hscale_low0)
    have hRHS_le : (1/1000000000 : ℝ) * Y / (Real.log N)^2 + (1/1000000000 : ℝ) * Y / (Real.log N)^2 + (1/10000000000 : ℝ) * Y / (Real.log N)^2 + (1/1000000000 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 ≤ (1/100000000 : ℝ) * scale N Y n := by
      have hbase_nonneg : 0 ≤ Y / (Real.log N)^2 := by apply div_nonneg hYposR (sq_nonneg _)
      have hr2 : Y / (Real.log N)^2 ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := by
        have := mul_le_mul_of_nonneg_right hratio_ge1 hbase_nonneg
        calc Y / (Real.log N)^2 = 1 * (Y / (Real.log N)^2) := by ring
          _ ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * (Y / (Real.log N)^2) := this
          _ = ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := by ring
      (have hA1 : (1/1000000000 : ℝ) * Y / (Real.log N)^2 = (1/1000000000 : ℝ) * (Y / (Real.log N)^2) := by ring); (have hA2 : (1/10000000000 : ℝ) * Y / (Real.log N)^2 = (1/10000000000 : ℝ) * (Y / (Real.log N)^2) := by ring); (have hA3 : (1/1000000000 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 = (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by ring)
      have hbase_mul : (1/1000000000 : ℝ) * (Y / (Real.log N)^2) ≤
          (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) :=
        mul_le_mul_of_nonneg_left hr2 (by norm_num)
      have hbase_mul2 : (1/10000000000 : ℝ) * (Y / (Real.log N)^2) ≤
          (1/10000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) :=
        mul_le_mul_of_nonneg_left hr2 (by norm_num)
      calc (1/1000000000 : ℝ) * Y / (Real.log N)^2 +
            (1/1000000000 : ℝ) * Y / (Real.log N)^2 +
            (1/10000000000 : ℝ) * Y / (Real.log N)^2 +
            (1/1000000000 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2
          ≤ (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) +
            (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) +
            (1/10000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) +
            (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by
              rw [hA1, hA2, hA3]
              exact add_le_add (add_le_add (add_le_add hbase_mul hbase_mul) hbase_mul2) le_rfl
        _ = (31/10000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by ring
        _ ≤ (1/200000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by
            have hpos2 : 0 ≤ (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) :=
              mul_nonneg (mul_nonneg hratio_nonneg hYposR) (by positivity)
            exact mul_le_mul_of_nonneg_right (by norm_num) hpos2
        _ = (1/100000000 : ℝ) * ((1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by
            ring
        _ ≤ (1/100000000 : ℝ) * scale N Y n :=
            mul_le_mul_of_nonneg_left hscale_low' (by norm_num)
    (have hfinal : |∑ a ∈ S0A, (F a - LS a)| ≤ 0.00000001 * scale N Y n := by (have htarget_eq : (0.00000001 : ℝ) * scale N Y n = (1/100000000 : ℝ) * scale N Y n := by norm_num); rw [htarget_eq]; exact hTotal.trans (hsum_small.trans hRHS_le)); exact hfinal
  exact Filter.eventually_atTop.mp hEv
private theorem high_A_bound_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) :
    ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
      let Y : ℝ := localization N ε
      let zlo : ℝ := Y ^ delta ε
      let zhi : ℝ := Y ^ (16 / 135 : ℝ)
      let L0 : ℝ := Y ^ (119 / 135 : ℝ)
      let U : ℝ := Y ^ (1 - delta ε)
      let gM : ℕ → ℕ := fun m =>
        ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
      let Sset : ℕ → Finset ℕ := fun m =>
        m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
      let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
      let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
      let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
      let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
      let Lhigh : ℕ → ℝ := fun a =>
        ∑ l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), vC (a / l)
      |∑ a ∈ sourceSet false N Y n 1, Lhigh a| ≤ 0.000000005 * scale N Y n := by
  (have hεsmall : ε ≤ 1/1000 := by (have hc : (16/135:ℝ)^3/8 ≤ 1/1000 := by norm_num); linarith); obtain ⟨T0,hT0⟩ := window_threshold_k7q2 ε hε hεsmall
  have hW : ∀ᶠ N : ℝ in Filter.atTop, (2 ≤ N ∧ 2 * localization N ε + windowLength N ε ≤ N ∧
      1 < localization N ε ∧ 16 ≤ Real.log N ∧ windowLength N ε ≤ localization N ε) :=
    Filter.eventually_atTop.mpr ⟨T0, hT0⟩
  (have hLogHuge : ∀ᶠ N : ℝ in Filter.atTop, (10:ℝ)^6 ≤ Real.log N := by rw [Filter.eventually_atTop]; refine ⟨Real.exp ((10:ℝ)^6), fun N hN => ?_⟩; (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h); (have hcYpos : 0 < 7/12 + ε := by linarith); (have hcApos : 0 < 7/108 + 12*ε := by linarith); (have hcAcY : 7/108 + 12*ε < 7/12 + ε := by nlinarith)
  have hHighTol : ∀ᶠ N : ℝ in Filter.atTop,
      336 * (Real.log N)^3 * N^(7/108 + 12*ε) ≤ (1/1000000000 : ℝ) * N^(7/12 + ε) :=
    eventually_log_pow_mul_pow_le_k7q2 3 (by norm_num) (7/108 + 12*ε) (7/12 + ε) 336
      (1/1000000000) (by norm_num) (by norm_num) hcAcY
  have hEv : ∀ᶠ N : ℝ in Filter.atTop, ∀ n ∈ window N ε, let Y : ℝ := localization N ε; let zlo : ℝ := Y ^ delta ε; let zhi : ℝ := Y ^ (16 / 135 : ℝ); let L0 : ℝ := Y ^ (119 / 135 : ℝ); let U : ℝ := Y ^ (1 - delta ε); let gM : ℕ → ℕ := fun m => ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card; let Sset : ℕ → Finset ℕ := fun m => m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi); let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ); let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U; let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1); let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0; let Lhigh : ℕ → ℝ := fun a => ∑ l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), vC (a / l); |∑ a ∈ sourceSet false N Y n 1, Lhigh a| ≤ 0.000000005 * scale N Y n := by
    filter_upwards [hW, hLogHuge, hHighTol] with N hW hLogHuge hHighTol; intro n hn; intro Y zlo zhi L0 U gM Sset RP InI theta vC Lhigh; rcases hW with ⟨hN2, hsmallN, hY1raw, hlog16, hAYraw⟩; (have hYdef : Y = localization N ε := rfl); (have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hN2); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < Y := by simpa [hYdef] using hY1raw); (have hAY : windowLength N ε ≤ Y := by simpa [hYdef] using hAYraw); (have hsmallN' : 2 * Y + windowLength N ε ≤ N := by (have h := hsmallN); rw [← hYdef] at h; exact h); (have hApos : 0 < windowLength N ε := by unfold windowLength; exact Real.rpow_pos_of_pos hNpos _); (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hYlarge : (2:ℝ)^15 < Y := by (have hExpN : N ^ (1/4:ℝ) = Real.exp ((Real.log N)/4) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf); (have hY_ge : N ^ (1/4:ℝ) ≤ Y := by rw [hYdef]; unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hExp : Real.exp 250000 ≤ N ^ (1/4:ℝ) := by rw [hExpN]; apply Real.exp_le_exp.mpr; linarith); (have hbig : (2:ℝ)^15 < Real.exp 250000 := by (have := Real.add_one_le_exp 250000); (have hnum : (2:ℝ)^15 < 250001 := by norm_num); linarith); linarith); (have hzhi_pos : 0 < zhi := by dsimp only [zhi]; exact Real.rpow_pos_of_pos hYpos _); (have hL0pos : 0 < L0 := by dsimp only [L0]; exact Real.rpow_pos_of_pos hYpos _); (have hzhi_mul_L0 : zhi * L0 = Y := by dsimp only [zhi, L0]; rw [← Real.rpow_add hYpos]; norm_num); unfold window at hn; obtain ⟨hnIoc, hnEven⟩ := mem_filter.mp hn; obtain ⟨hfloorN_lt, hn_le_floor⟩ := mem_Ioc.mp hnIoc; (have hn_le : (n:ℝ) ≤ N + windowLength N ε := by (have h1 : (n:ℝ) ≤ (⌊N + windowLength N ε⌋₊ : ℝ) := by exact_mod_cast hn_le_floor); (have h2 : (⌊N + windowLength N ε⌋₊ : ℝ) ≤ N + windowLength N ε := Nat.floor_le (by linarith)); linarith); (have hN_lt_n : N < (n:ℝ) := by (have h1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N); (have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ (n:ℝ) := by (have : ⌊N⌋₊ + 1 ≤ n := by omega); exact_mod_cast this); linarith); (have hS0A_lt_AY : ∀ a ∈ sourceSet false N Y n 1, (a:ℝ) < windowLength N ε + Y := by intro a ha; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; (have hna_eq : ((n - a : ℕ) : ℝ) = (n:ℝ) - (a:ℝ) := Nat.cast_sub hle_n); (have h1 : N - Y < (n:ℝ) - (a:ℝ) := by have := hlow; rwa [hna_eq] at this); linarith); (have hS0A_le2Y : ∀ a ∈ sourceSet false N Y n 1, (a:ℝ) ≤ 2 * Y := by intro a ha; have := hS0A_lt_AY a ha; linarith); (have hS0A_pos : ∀ a ∈ sourceSet false N Y n 1, 0 < a := by intro a ha; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; omega); (have hvC : ∀ m, 0 ≤ vC m ∧ vC m ≤ 28 := by intro m; (have h := vC_bounds_k7q2 ε Y hε hY1 hYlarge m); simpa only [Sset, RP, InI, theta, vC, gM, zlo, zhi, L0, U] using h); (have hLhigh_nonneg : ∀ a ∈ sourceSet false N Y n 1, 0 ≤ Lhigh a := by intro a ha; dsimp only [Lhigh]; apply Finset.sum_nonneg; intro l hl; exact (hvC (a / l)).1)
    have hLhigh_term_bound : ∀ a ∈ sourceSet false N Y n 1, Lhigh a ≤ 28 * (Real.log (2 * Y) / Real.log 2) := by
      intro a ha; (have hapos : 0 < a := hS0A_pos a ha); (have ha2Y : (a:ℝ) ≤ 2 * Y := hS0A_le2Y a ha); (have hcardle : ((a.primeFactors.card : ℕ) : ℝ) ≤ Real.log (2 * Y) / Real.log 2 := log_primeFactors_card_le_k7q2 Y a hapos ha2Y)
      have hsumle : Lhigh a ≤ 28 * ((a.primeFactors.card : ℕ) : ℝ) := by
        have h1 : Lhigh a = ∑ l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), vC (a / l) := rfl
        calc (∑ l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), vC (a / l))
            ≤ ∑ _l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), (28:ℝ) :=
              Finset.sum_le_sum (fun l hl => (hvC (a / l)).2)
          _ = 28 * ((a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 28 * ((a.primeFactors.card : ℕ) : ℝ) := by
              have hsub := Finset.filter_subset (fun l : ℕ => ¬ (l:ℝ) < zhi) a.primeFactors
              have hcardnat : (a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi)).card ≤ a.primeFactors.card :=
                Finset.card_le_card hsub
              have hcardR : ((a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi)).card : ℝ) ≤ ((a.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hcardnat
              exact mul_le_mul_of_nonneg_left hcardR (by norm_num)
      exact hsumle.trans (mul_le_mul_of_nonneg_left hcardle (by norm_num))
    (have hLhigh_zero_le : ∀ a ∈ sourceSet false N Y n 1, (a:ℝ) ≤ Y → Lhigh a = 0 := by intro a ha haY; dsimp only [Lhigh]; apply Finset.sum_eq_zero; intro l hl; (have hf := mem_filter.mp hl); (have hlpf : l ∈ a.primeFactors := hf.1); (have hnotlt : ¬ (l:ℝ) < zhi := hf.2); (have hlzhi : zhi ≤ (l:ℝ) := le_of_not_gt hnotlt); (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hldvd : l ∣ a := (Nat.mem_primeFactors.mp hlpf).2.1); (have hapos : 0 < a := hS0A_pos a ha); (have hmul : a / l * l = a := Nat.div_mul_cancel hldvd); by_contra hvne; (have hcond : RP (a / l) ∧ InI (a / l) := by dsimp only [vC] at hvne; by_contra hnot; rw [if_neg hnot] at hvne; exact hvne rfl); (have hmgt : L0 < ((a / l : ℕ) : ℝ) := hcond.2.1); (have hmRpos : 0 < ((a / l : ℕ) : ℝ) := lt_trans hL0pos hmgt); (have hlRpos : 0 < (l:ℝ) := by exact_mod_cast hlp.pos); (have hprod : (l:ℝ) * ((a / l : ℕ) : ℝ) = (a:ℝ) := by (have hcast : ((a / l : ℕ) : ℝ) = (a:ℝ)/(l:ℝ) := Nat.cast_div hldvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); rw [hcast, mul_div_cancel₀ _ hlRpos.ne']); (have hlt1 : Y < (l:ℝ) * ((a / l : ℕ) : ℝ) := by (have h1 : zhi * L0 < (l:ℝ) * ((a / l : ℕ) : ℝ) := by (have hmul_le : zhi * L0 ≤ (l:ℝ) * L0 := mul_le_mul_of_nonneg_right hlzhi hL0pos.le); (have hmul_lt : (l:ℝ) * L0 < (l:ℝ) * ((a / l : ℕ) : ℝ) := mul_lt_mul_of_pos_left hmgt hlRpos); exact lt_of_le_of_lt hmul_le hmul_lt); rwa [hzhi_mul_L0] at h1); rw [hprod] at hlt1; linarith); (have hsum_le_filter : (∑ a ∈ sourceSet false N Y n 1, Lhigh a) ≤ ∑ a ∈ (sourceSet false N Y n 1).filter (fun a : ℕ => Y < (a:ℝ)), Lhigh a := by rw [← Finset.sum_filter_add_sum_filter_not (sourceSet false N Y n 1) (fun a : ℕ => Y < (a:ℝ)) Lhigh]; (have hzero : ∑ a ∈ (sourceSet false N Y n 1).filter (fun a : ℕ => ¬ Y < (a:ℝ)), Lhigh a = 0 := by apply Finset.sum_eq_zero; intro a ha; rw [mem_filter] at ha; exact hLhigh_zero_le a ha.1 (le_of_not_gt ha.2)); rw [hzero, add_zero]); (have hfilter_card : (((sourceSet false N Y n 1).filter (fun a : ℕ => Y < (a:ℝ))).card : ℝ) ≤ windowLength N ε + 2 := by apply card_Ioc_real_le_k7q2 _ Y (windowLength N ε) hYpos.le hApos.le; intro a ha; rw [mem_filter] at ha; (have hlt := ha.2); (have hle := le_of_lt (hS0A_lt_AY a ha.1)); exact ⟨hlt, by linarith⟩); (have hsum_bound : (∑ a ∈ sourceSet false N Y n 1, Lhigh a) ≤ (windowLength N ε + 2) * (28 * (Real.log (2 * Y) / Real.log 2)) := by (have h1 : (∑ a ∈ (sourceSet false N Y n 1).filter (fun a : ℕ => Y < (a:ℝ)), Lhigh a) ≤ ∑ _a ∈ (sourceSet false N Y n 1).filter (fun a : ℕ => Y < (a:ℝ)), (28 * (Real.log (2 * Y) / Real.log 2)) := by apply Finset.sum_le_sum; intro a ha; rw [mem_filter] at ha; exact hLhigh_term_bound a ha.1); (have h2 : (∑ _a ∈ (sourceSet false N Y n 1).filter (fun a : ℕ => Y < (a:ℝ)), (28 * (Real.log (2 * Y) / Real.log 2))) = (((sourceSet false N Y n 1).filter (fun a : ℕ => Y < (a:ℝ))).card : ℝ) * (28 * (Real.log (2 * Y) / Real.log 2)) := by rw [Finset.sum_const, nsmul_eq_mul]); (have h3 : (((sourceSet false N Y n 1).filter (fun a : ℕ => Y < (a:ℝ))).card : ℝ) * (28 * (Real.log (2 * Y) / Real.log 2)) ≤ (windowLength N ε + 2) * (28 * (Real.log (2 * Y) / Real.log 2)) := by apply mul_le_mul_of_nonneg_right hfilter_card; apply mul_nonneg (by norm_num); apply div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le); exact hsum_le_filter.trans (h1.trans (h2 ▸ h3))); (have hlog_bound : Real.log (2 * Y) / Real.log 2 ≤ 4 * Real.log N := by (have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)); (have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]); (have hY_le_N : Real.log Y ≤ Real.log N := by dsimp only [Y]; rw [localization, Real.log_rpow hNpos]; (have he : 7/12 + ε ≤ 1 := by linarith); nlinarith [Real.log_pos hN1]); (have hlog2Y : Real.log (2 * Y) ≤ 2 * Real.log N := by rw [Real.log_mul (by norm_num) hYpos.ne']; (have hlogNge1 : 1 ≤ Real.log N := by linarith); linarith); (have hinv_log2 : (Real.log 2)⁻¹ ≤ 2 := by (have hgt : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]); (have := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1/2) hgt); (have heq : (1:ℝ)/(1/2) = 2 := by norm_num); rw [one_div] at this; linarith [this]); rw [div_eq_mul_inv]; (have h := mul_le_mul hlog2Y hinv_log2 (by positivity : 0 ≤ (Real.log 2)⁻¹) (by linarith [Real.log_pos hN1])); nlinarith [Real.log_pos hN1])
    have hsum_bound' : (∑ a ∈ sourceSet false N Y n 1, Lhigh a) ≤ (windowLength N ε + 2) * (112 * Real.log N) := by
      (have h := hsum_bound); (have h1 : (28:ℝ) * (Real.log (2 * Y) / Real.log 2) ≤ 28 * (4 * Real.log N) := mul_le_mul_of_nonneg_left hlog_bound (by norm_num))
      have h2 : (windowLength N ε + 2) * (28 * (Real.log (2 * Y) / Real.log 2)) ≤
          (windowLength N ε + 2) * (28 * (4 * Real.log N)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    (have hA_ge1 : 1 ≤ windowLength N ε := by dsimp only [windowLength]; exact Real.one_le_rpow hN1.le (by linarith)); (have hAplus : windowLength N ε + 2 ≤ 3 * windowLength N ε := by linarith); (have habs_sum : |∑ a ∈ sourceSet false N Y n 1, Lhigh a| = ∑ a ∈ sourceSet false N Y n 1, Lhigh a := by rw [abs_of_nonneg]; apply Finset.sum_nonneg; intro a ha; exact hLhigh_nonneg a ha)
    have hhigh_final : |∑ a ∈ sourceSet false N Y n 1, Lhigh a| ≤ 336 * windowLength N ε * Real.log N := by
      rw [habs_sum]; (have h1 : (∑ a ∈ sourceSet false N Y n 1, Lhigh a) ≤ (3 * windowLength N ε) * (112 * Real.log N) := by refine hsum_bound'.trans ?_; exact mul_le_mul_of_nonneg_right hAplus (by positivity))
      calc (∑ a ∈ sourceSet false N Y n 1, Lhigh a) ≤ (3 * windowLength N ε) * (112 * Real.log N) := h1
        _ = 336 * windowLength N ε * Real.log N := by ring
    (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogN2pos : 0 < (Real.log N)^2 := sq_pos_of_pos hlogNpos); (have hHighTol' : 336 * (Real.log N) * windowLength N ε ≤ (1/1000000000 : ℝ) * Y / (Real.log N)^2 := by (have hh := hHighTol); (have hA_Npow : windowLength N ε = N^(7/108 + 12*ε) := rfl); (have hY_Npow : Y = N^(7/12 + ε) := by rw [hYdef]; unfold localization; rfl); rw [← hA_Npow, ← hY_Npow] at hh; (have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 / (Real.log N)^2)); (have hleft : (336 * (Real.log N)^3 * windowLength N ε) * (1 / (Real.log N)^2) = 336 * (Real.log N) * windowLength N ε := by field_simp [hlogNpos.ne']); (have hright : ((1/1000000000 : ℝ) * Y) * (1 / (Real.log N)^2) = (1/1000000000 : ℝ) * Y / (Real.log N)^2 := by ring); rw [hleft, hright] at hmul; linarith); (have hscale_low0 := scale_lower_k7q2 ε N Y n hε (le_trans hεsmall (by norm_num)) hYdef hN2 hn); (have hnpos : 0 < n := by (have h1 : (0:ℝ) < (n:ℝ) := lt_trans hNpos hN_lt_n); (have hnz : n ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1); exact Nat.pos_of_ne_zero hnz); (have hratio_ge1 : 1 ≤ (n:ℝ)/(Nat.totient n : ℝ) := by (have hle : (Nat.totient n : ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.totient_le n); (have hpos : 0 < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hnpos); rw [le_div_iff₀ hpos]; simpa using hle); (have hYposR : 0 ≤ Y := hYpos.le); (have hratio_nonneg : 0 ≤ (n:ℝ)/(Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact_mod_cast (Nat.totient_pos.mpr hnpos).le)
    have hbase_le : Y / (Real.log N)^2 ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := by
      (have hb : 0 ≤ Y / (Real.log N)^2 := div_nonneg hYposR hlogN2pos.le); (have := mul_le_mul_of_nonneg_right hratio_ge1 hb)
      calc Y / (Real.log N)^2 = 1 * (Y / (Real.log N)^2) := by ring
        _ ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * (Y / (Real.log N)^2) := this
        _ = ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := by ring
    have hfinal : |∑ a ∈ sourceSet false N Y n 1, Lhigh a| ≤ 0.000000005 * scale N Y n := by
      (have h1 : |∑ a ∈ sourceSet false N Y n 1, Lhigh a| ≤ (1/1000000000 : ℝ) * Y / (Real.log N)^2 := by exact hhigh_final.trans (by have := hHighTol'; linarith)); (have h2 : (1/1000000000 : ℝ) * Y / (Real.log N)^2 ≤ (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by (have := mul_le_mul_of_nonneg_left hbase_le (by norm_num : (0:ℝ) ≤ 1/1000000000)); simpa [mul_assoc, mul_div_assoc] using this); (have hscale_low' : (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 ≤ scale N Y n := hscale_low0); (have h3 : (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) ≤ (5/1000000000 : ℝ) * ((1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by (have hpos : 0 ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := by positivity); (have heq : (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) = (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := rfl); rw [heq]; (have heq2 : (5/1000000000 : ℝ) * ((1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) = (5/2000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by ring); rw [heq2]; exact mul_le_mul_of_nonneg_right (by norm_num) hpos)
      calc |∑ a ∈ sourceSet false N Y n 1, Lhigh a|
          ≤ (1/1000000000 : ℝ) * Y / (Real.log N)^2 := h1
        _ ≤ (1/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := h2
        _ ≤ (5/1000000000 : ℝ) * ((1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := h3
        _ = (5/1000000000 : ℝ) * ((1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := rfl
        _ ≤ 0.000000005 * scale N Y n := by
            have h4 : (5/1000000000 : ℝ) * ((1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) ≤
                (5/1000000000 : ℝ) * scale N Y n :=
              mul_le_mul_of_nonneg_left hscale_low' (by norm_num)
            have heq : (0.000000005 : ℝ) = 5/1000000000 := by norm_num
            rw [heq]
            exact h4
    exact hfinal
  exact Filter.eventually_atTop.mp hEv
private theorem excess_B_bound_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) :
    ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
      let Y : ℝ := localization N ε
      let zlo : ℝ := Y ^ delta ε
      let zhi : ℝ := Y ^ (16 / 135 : ℝ)
      let L0 : ℝ := Y ^ (119 / 135 : ℝ)
      let U : ℝ := Y ^ (1 - delta ε)
      let gM : ℕ → ℕ := fun m =>
        ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
      let Sset : ℕ → Finset ℕ := fun m =>
        m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
      let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
      let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
      let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
      let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
      let F : ℕ → ℝ := fun a => if zlo ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < zhi then (gM a : ℝ) else 0
      let LS : ℕ → ℝ := fun a => ∑ l ∈ Sset a, vC (a / l)
      |∑ a ∈ sourceSet true N Y n 1, (F a - LS a)| ≤ 0.00000001 * Y / Real.log Y := by
  (have hεsmall : ε ≤ 1/1000 := by (have hc : (16/135:ℝ)^3/8 ≤ 1/1000 := by norm_num); linarith); obtain ⟨T0,hT0⟩ := window_threshold_k7q2 ε hε hεsmall
  have hW : ∀ᶠ N : ℝ in Filter.atTop, (2 ≤ N ∧ 2 * localization N ε + windowLength N ε ≤ N ∧
      1 < localization N ε ∧ 16 ≤ Real.log N ∧ windowLength N ε ≤ localization N ε) :=
    Filter.eventually_atTop.mpr ⟨T0, hT0⟩
  (have hLogHuge : ∀ᶠ N : ℝ in Filter.atTop, (10:ℝ)^6 ≤ Real.log N := by rw [Filter.eventually_atTop]; refine ⟨Real.exp ((10:ℝ)^6), fun N hN => ?_⟩; (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h); (have hcYpos : 0 < 7/12 + ε := by linarith); (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hPowZlo : ∀ᶠ N : ℝ in Filter.atTop, (100:ℝ) * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * delta ε) := eventually_pow_le_k7q2 0 ((7/12+ε)*delta ε) 100 1 (by norm_num) (by norm_num) (by nlinarith))
  have hT1 : ∀ᶠ N : ℝ in Filter.atTop,
      224 * (Real.log N)^1 * N^(-((7/12+ε)*delta ε)) ≤ (3/1000000000 : ℝ) * N^(0:ℝ) :=
    eventually_log_pow_mul_pow_le_k7q2 1 (by norm_num) (-((7/12+ε)*delta ε)) 0 224 (3/1000000000)
      (by norm_num) (by norm_num) (by nlinarith)
  have hT2 : ∀ᶠ N : ℝ in Filter.atTop,
      28 * (Real.log N)^1 * N^((7/12+ε)*(16/135)) ≤ (3/1000000000 : ℝ) * N^((7/12+ε)) :=
    eventually_log_pow_mul_pow_le_k7q2 1 (by norm_num) ((7/12+ε)*(16/135)) (7/12+ε) 28 (3/1000000000)
      (by norm_num) (by norm_num) (by nlinarith)
  have hT3 : ∀ᶠ N : ℝ in Filter.atTop,
      28 * (Real.log N)^1 * N^(0:ℝ) ≤ (3/1000000000 : ℝ) * N^((7/12+ε)) :=
    eventually_log_pow_mul_pow_le_k7q2 1 (by norm_num) 0 (7/12+ε) 28 (3/1000000000)
      (by norm_num) (by norm_num) (by nlinarith)
  have hEv : ∀ᶠ N : ℝ in Filter.atTop, ∀ n ∈ window N ε, let Y : ℝ := localization N ε; let zlo : ℝ := Y ^ delta ε; let zhi : ℝ := Y ^ (16 / 135 : ℝ); let L0 : ℝ := Y ^ (119 / 135 : ℝ); let U : ℝ := Y ^ (1 - delta ε); let gM : ℕ → ℕ := fun m => ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card; let Sset : ℕ → Finset ℕ := fun m => m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi); let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ); let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U; let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1); let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0; let F : ℕ → ℝ := fun a => if zlo ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < zhi then (gM a : ℝ) else 0; let LS : ℕ → ℝ := fun a => ∑ l ∈ Sset a, vC (a / l); |∑ a ∈ sourceSet true N Y n 1, (F a - LS a)| ≤ 0.00000001 * Y / Real.log Y := by
    filter_upwards [hW, hLogHuge, hPowZlo, hT1, hT2, hT3] with N hW hLogHuge hPowZlo hT1 hT2 hT3; intro n hn; intro Y zlo zhi L0 U gM Sset RP InI theta vC F LS; rcases hW with ⟨hN2, hsmallN, hY1raw, hlog16, hAYraw⟩; (have hYdef : Y = localization N ε := rfl); (have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hN2); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < Y := by simpa [hYdef] using hY1raw); (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hYlarge : (2:ℝ)^15 < Y := by (have hExpN : N ^ (1/4:ℝ) = Real.exp ((Real.log N)/4) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf); (have hY_ge : N ^ (1/4:ℝ) ≤ Y := by rw [hYdef]; unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hExp : Real.exp 250000 ≤ N ^ (1/4:ℝ) := by rw [hExpN]; apply Real.exp_le_exp.mpr; linarith); (have hbig : (2:ℝ)^15 < Real.exp 250000 := by (have := Real.add_one_le_exp 250000); (have hnum : (2:ℝ)^15 < 250001 := by norm_num); linarith); linarith); (have hzlo_ge100 : 100 ≤ zlo := by (have h := hPowZlo); simp only [Real.rpow_zero, mul_one] at h; (have hEq : N ^ ((7/12+ε)*delta ε) = zlo := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rw [hEq] at h; simpa using h); (have hzlo_pos : 0 < zlo := by linarith); (have hzhi_pos : 0 < zhi := by dsimp only [zhi]; exact Real.rpow_pos_of_pos hYpos _); (have hL0pos : 0 < L0 := by dsimp only [L0]; exact Real.rpow_pos_of_pos hYpos _); (have hUpos : 0 < U := by dsimp only [U]; exact Real.rpow_pos_of_pos hYpos _); (have hzlo_mul_U : zlo * U = Y := by dsimp only [zlo, U]; rw [← Real.rpow_add hYpos]; norm_num); (have hzhi_mul_L0 : zhi * L0 = Y := by dsimp only [zhi, L0]; rw [← Real.rpow_add hYpos]; norm_num); (have hδcut := delta_le_eight_135_k7q2 ε hε hε0); (let S0B : Finset ℕ := sourceSet true N Y n 1); (let Ec : ℕ → Prop := fun a => RP a ∧ ((∃ l ∈ Sset a, l * l ∣ a) ∨ (∃ l ∈ Sset a, ¬ InI (a / l)))); (have hPerA : ∀ a ∈ S0B, |F a - LS a| ≤ 28 * (if Ec a then (1:ℝ) else 0) := by intro a ha; (have hspec := (sourceSet_true_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hYlt, hle2Y⟩; (have hpa := perA_defect_k7q2 ε Y hε hY1 hYlarge hδpos (le_trans hδcut (by norm_num)) a (by omega) hle2Y); simpa only [Ec, Sset, RP, InI, theta, vC, F, LS, gM, zlo, zhi, L0, U] using hpa)
    have hsum_le : |∑ a ∈ S0B, (F a - LS a)| ≤ 28 * ((S0B.filter Ec).card : ℝ) := by
      (have habs := Finset.abs_sum_le_sum_abs (fun a => F a - LS a) S0B); (have h1 : ∑ a ∈ S0B, |F a - LS a| ≤ ∑ a ∈ S0B, 28 * (if Ec a then (1:ℝ) else 0) := Finset.sum_le_sum (fun a ha => hPerA a ha))
      calc |∑ a ∈ S0B, (F a - LS a)|
          ≤ ∑ a ∈ S0B, |F a - LS a| := habs
        _ ≤ ∑ a ∈ S0B, 28 * (if Ec a then (1:ℝ) else 0) := h1
        _ = 28 * ∑ a ∈ S0B, (if Ec a then (1:ℝ) else 0) := by rw [Finset.mul_sum]
        _ = 28 * ((S0B.filter Ec).card : ℝ) := by rw [Finset.sum_boole]
    let E1 : Finset ℕ := S0B.filter (fun a => ∃ l ∈ Sset a, l * l ∣ a)
    have hExc_sub : S0B.filter Ec ⊆ E1 := by
      intro a ha; rw [mem_filter] at ha; rcases ha with ⟨haS, hRP, hsq | hout⟩
      · exact mem_filter.mpr ⟨haS, hsq⟩
      · exfalso; rcases hout with ⟨l, hlS, hnotI⟩; dsimp only [Sset] at hlS; rw [mem_filter] at hlS; obtain ⟨hlpf, hllo, hlhi⟩ := hlS; (have hspec := (sourceSet_true_mem_k7q2 N Y n 1 a).mp haS); rcases hspec with ⟨_, hge1, hle_n, hYlt, hle2Y⟩; (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hldvd : l ∣ a := (Nat.mem_primeFactors.mp hlpf).2.1); (have hlpos : 0 < l := hlp.pos); (have hmul : a / l * l = a := Nat.div_mul_cancel hldvd); (have hmcast : ((a / l : ℕ) : ℝ) = (a:ℝ)/(l:ℝ) := Nat.cast_div hldvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); (have hmRpos : 0 < (l:ℝ) := by exact_mod_cast hlpos); (have hmlt : L0 < ((a / l : ℕ) : ℝ) := by rw [hmcast]; (have h1 : Y / zhi < (a:ℝ) / (l:ℝ) := by (have hnum : Y < (a:ℝ) := hYlt); (have hden : (l:ℝ) < zhi := hlhi); (have hzhipos : 0 < zhi := hzhi_pos); (have hlRpos' : 0 < (l:ℝ) := by exact_mod_cast hlpos); rw [div_lt_div_iff₀ hzhipos hlRpos']; nlinarith); (have h2 : Y / zhi = L0 := by rw [← hzhi_mul_L0]; field_simp [hzhi_pos.ne']); linarith); (have hmle2U : ((a / l : ℕ) : ℝ) ≤ 2 * U := by rw [hmcast]; (have hnum : (a:ℝ) ≤ 2 * Y := hle2Y); (have hden : zlo ≤ (l:ℝ) := hllo); (have hstep1 : (a:ℝ)/(l:ℝ) ≤ (2*Y)/(l:ℝ) := div_le_div_of_nonneg_right hnum hmRpos.le); (have hstep2 : (2*Y)/(l:ℝ) ≤ (2*Y)/zlo := div_le_div_of_nonneg_left (by linarith) hzlo_pos hden); (have h2 : (2*Y)/zlo = 2 * U := by rw [← hzlo_mul_U]; field_simp [hzlo_pos.ne']); linarith); exact hnotI ⟨hmlt, hmle2U⟩
    (have hcard_Ec : ((S0B.filter Ec).card : ℝ) ≤ (E1.card : ℝ) := by exact_mod_cast Finset.card_le_card hExc_sub); (let M2 : ℕ := ⌊2 * Y⌋₊); (let PS : Finset ℕ := (range (⌊zhi⌋₊ + 1)).filter (fun l : ℕ => l.Prime ∧ zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)); (have hS0B_le_floor : ∀ a ∈ S0B, a ≤ M2 := by intro a ha; (have hspec := (sourceSet_true_mem_k7q2 N Y n 1 a).mp ha); exact Nat.le_floor hspec.2.2.2.2); (have hSset_to_PS : ∀ a ∈ S0B, ∀ l ∈ Sset a, l ∈ PS := by intro a ha l hl; dsimp only [Sset] at hl; rw [mem_filter] at hl; obtain ⟨hlpf, hllo, hlhi⟩ := hl; (have hlp : l.Prime := (Nat.mem_primeFactors.mp hlpf).1); (have hlrange : l < ⌊zhi⌋₊ + 1 := by (have hle : l ≤ ⌊zhi⌋₊ := Nat.le_floor (le_of_lt hlhi)); omega); dsimp only [PS]; exact mem_filter.mpr ⟨mem_range.mpr hlrange, hlp, hllo, hlhi⟩)
    have hE1_bound : (E1.card : ℝ) ≤ 8 * Y / zlo + zhi + 1 := by
      (have hE1sub : E1 ⊆ PS.biUnion (fun l => S0B.filter (fun a => l * l ∣ a)) := by intro a ha; dsimp only [E1] at ha; rw [mem_filter] at ha; rcases ha with ⟨haS, l, hlS, hsq⟩; exact mem_biUnion.mpr ⟨l, hSset_to_PS a haS l hlS, mem_filter.mpr ⟨haS, hsq⟩⟩); (have hcard_union : E1.card ≤ ∑ l ∈ PS, (S0B.filter (fun a => l * l ∣ a)).card := (Finset.card_le_card hE1sub).trans Finset.card_biUnion_le); (have hterm : ∀ l ∈ PS, (((S0B.filter (fun a => l * l ∣ a)).card : ℕ) : ℝ) ≤ 2 * Y / (l:ℝ)^2 + 1 := by intro l hl; (have hlp : l.Prime := (mem_filter.mp hl).2.1); (have hllpos : 0 < l * l := Nat.mul_pos hlp.pos hlp.pos); (have hnat := card_multiples_le_k7q2 S0B M2 (l * l) hllpos (by intro a ha; exact hS0B_le_floor a ha)); (have hcast : (((S0B.filter (fun a => l * l ∣ a)).card : ℕ) : ℝ) ≤ ((M2 / (l * l) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat); rw [Nat.cast_add, Nat.cast_one] at hcast; (have hdiv : ((M2 / (l * l) : ℕ) : ℝ) ≤ 2 * Y / (l:ℝ)^2 := by (have h1 : ((M2 / (l * l) : ℕ) : ℝ) ≤ (M2:ℝ) / ((l*l:ℕ):ℝ) := by simpa using Nat.cast_div_le (α := ℝ) (m := M2) (n := l * l)); (have hden : ((l * l : ℕ) : ℝ) = (l:ℝ)^2 := by push_cast; ring); rw [hden] at h1; (have hM2le : (M2:ℝ) ≤ 2 * Y := by dsimp only [M2]; exact Nat.floor_le (by linarith)); (have hdenpos : 0 < (l:ℝ)^2 := by (have hlRpos : (0:ℝ) < (l:ℝ) := by exact_mod_cast hlp.pos); exact pow_pos hlRpos 2); exact h1.trans (div_le_div_of_nonneg_right hM2le hdenpos.le)); linarith); (have hE1R : (E1.card : ℝ) ≤ ∑ l ∈ PS, (2 * Y / (l:ℝ)^2 + 1) := by (have hA : (E1.card : ℝ) ≤ ∑ l ∈ PS, (((S0B.filter (fun a => l * l ∣ a)).card : ℕ) : ℝ) := by exact_mod_cast hcard_union); refine hA.trans (Finset.sum_le_sum (fun l hl => hterm l hl)))
      have hsum_formula : (∑ l ∈ PS, (2 * Y / (l:ℝ)^2 + 1)) = 2 * Y * (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) + (PS.card : ℝ) := by
        rw [Finset.sum_add_distrib]; congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l hl; rw [div_eq_mul_one_div]
        · rw [Finset.sum_const, nsmul_eq_mul]; norm_num
      (have hN0_ge2 : 2 ≤ ⌊zlo⌋₊ := by (have h2z : (2:ℝ) ≤ zlo := le_trans (by norm_num : (2:ℝ) ≤ 100) hzlo_ge100); exact Nat.le_floor h2z); (have hsum_inv : (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) ≤ 2 / ((⌊zlo⌋₊ : ℕ) : ℝ) := by apply sum_inv_sq_le_k7q2 PS ⌊zlo⌋₊ hN0_ge2; intro l hl; (have hlo : zlo ≤ (l:ℝ) := (mem_filter.mp hl).2.2.1); (have hfloor_le : ((⌊zlo⌋₊ : ℕ) : ℝ) ≤ zlo := Nat.floor_le (by linarith [hzlo_pos])); exact_mod_cast (le_trans hfloor_le hlo)); (have hN0_half : zlo / 2 ≤ ((⌊zlo⌋₊ : ℕ) : ℝ) := by (have hle : ((⌊zlo⌋₊ : ℕ) : ℝ) ≤ zlo := Nat.floor_le (by linarith)); (have hlt : zlo < ((⌊zlo⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one zlo); linarith); (have hrec : 2 / ((⌊zlo⌋₊ : ℕ) : ℝ) ≤ 4 / zlo := by (have hposN : 0 < ((⌊zlo⌋₊ : ℕ) : ℝ) := by linarith); rw [div_le_div_iff₀ hposN hzlo_pos]; linarith [hN0_half]); (have hPScard : (PS.card : ℝ) ≤ zhi + 1 := by (have hsub_range : PS ⊆ range (⌊zhi⌋₊ + 1) := Finset.filter_subset _ _); (have hcardnat : PS.card ≤ ⌊zhi⌋₊ + 1 := (Finset.card_le_card hsub_range).trans (by simp)); (have hcast : (PS.card : ℝ) ≤ ((⌊zhi⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcardnat); rw [Nat.cast_add, Nat.cast_one] at hcast; (have hfloor : ((⌊zhi⌋₊ : ℕ) : ℝ) ≤ zhi := Nat.floor_le (by linarith)); linarith)
      calc (E1.card : ℝ)
          ≤ ∑ l ∈ PS, (2 * Y / (l:ℝ)^2 + 1) := hE1R
        _ = 2 * Y * (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) + (PS.card : ℝ) := hsum_formula
        _ ≤ 2 * Y * (4 / zlo) + (zhi + 1) := by
            have hsum_inv' : (∑ l ∈ PS, (1:ℝ)/(l:ℝ)^2) ≤ 4 / zlo :=
              hsum_inv.trans hrec
            have hYnn : 0 ≤ 2 * Y := mul_nonneg (by norm_num) hYpos.le
            exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv' hYnn) hPScard
        _ = 8 * Y / zlo + zhi + 1 := by ring
    have hTotal : |∑ a ∈ S0B, (F a - LS a)| ≤ 224 * Y / zlo + 28 * zhi + 28 := by
      (have h1 := hsum_le); (have h2 : 28 * ((S0B.filter Ec).card : ℝ) ≤ 28 * (E1.card : ℝ) := mul_le_mul_of_nonneg_left hcard_Ec (by norm_num))
      have h3 : 28 * (E1.card : ℝ) ≤ 224 * Y / zlo + 28 * zhi + 28 := by
        have := mul_le_mul_of_nonneg_left hE1_bound (by norm_num : (0:ℝ) ≤ 28)
        calc 28 * (E1.card : ℝ) ≤ 28 * (8 * Y / zlo + zhi + 1) := this
          _ = 224 * Y / zlo + 28 * zhi + 28 := by ring
      exact h1.trans (h2.trans h3)
    (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogYpos : 0 < Real.log Y := Real.log_pos hY1); (have hlogY_le : Real.log Y ≤ Real.log N := by rw [hYdef]; unfold localization; rw [Real.log_rpow hNpos]; (have he : 7/12 + ε ≤ 1 := by linarith); nlinarith [Real.log_pos hN1]); (have hzlo_Npow : zlo = N ^ ((7/12+ε) * delta ε) := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hzhi_Npow : zhi = N ^ ((7/12+ε) * (16/135)) := by dsimp only [zhi]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hY_Npow : Y = N ^ (7/12+ε) := by rw [hYdef]; unfold localization; rfl); (have hNpow_neg : N ^ (-((7/12+ε) * delta ε)) = 1 / zlo := by rw [Real.rpow_neg hNpos.le, hzlo_Npow, one_div]); (have hA1 : 224 * Y / zlo ≤ (3/1000000000 : ℝ) * Y / Real.log N := by (have hh := hT1); simp only [pow_one] at hh; rw [hNpow_neg] at hh; (have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Y / Real.log N)); (have hleft : (224 * Real.log N * (1 / zlo)) * (Y / Real.log N) = 224 * Y / zlo := by field_simp [hzlo_pos.ne', hlogNpos.ne']); (have hright : (3/1000000000 : ℝ) * N^(0:ℝ) * (Y / Real.log N) = (3/1000000000 : ℝ) * Y / Real.log N := by rw [Real.rpow_zero]; ring); rw [hleft, hright] at hmul; exact hmul); (have hA2 : 28 * zhi ≤ (3/1000000000 : ℝ) * Y / Real.log N := by (have hh := hT2); simp only [pow_one] at hh; rw [← hzhi_Npow, ← hY_Npow] at hh; (have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 / Real.log N)); (have hleft : (28 * Real.log N * zhi) * (1 / Real.log N) = 28 * zhi := by field_simp [hlogNpos.ne']); (have hright : ((3/1000000000 : ℝ) * Y) * (1 / Real.log N) = (3/1000000000 : ℝ) * Y / Real.log N := by ring); rw [hleft, hright] at hmul; exact hmul); (have hA3 : (28:ℝ) ≤ (3/1000000000 : ℝ) * Y / Real.log N := by (have hh := hT3); simp only [pow_one] at hh; rw [← hY_Npow] at hh; (have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 / Real.log N)); (have hleft : (28 * Real.log N * N^(0:ℝ)) * (1 / Real.log N) = 28 := by rw [Real.rpow_zero]; field_simp [hlogNpos.ne']); (have hright : ((3/1000000000 : ℝ) * Y) * (1 / Real.log N) = (3/1000000000 : ℝ) * Y / Real.log N := by ring); rw [hleft, hright] at hmul; exact hmul)
    have hsum_small : 224 * Y / zlo + 28 * zhi + 28 ≤ (9/1000000000 : ℝ) * Y / Real.log N := by
      calc 224 * Y / zlo + 28 * zhi + 28
          ≤ (3/1000000000) * Y / Real.log N + (3/1000000000) * Y / Real.log N +
            (3/1000000000) * Y / Real.log N := by linarith [hA1,hA2,hA3]
        _ = (9/1000000000 : ℝ) * Y / Real.log N := by ring
    (have hfinal : |∑ a ∈ S0B, (F a - LS a)| ≤ 0.00000001 * Y / Real.log Y := by (have htarget : (0.00000001 : ℝ) * Y / Real.log Y = (1/100000000 : ℝ) * Y / Real.log Y := by norm_num); (have h1 : (9/1000000000 : ℝ) * Y / Real.log N ≤ (1/100000000 : ℝ) * Y / Real.log N := by (have hYlog_nonneg : 0 ≤ Y / Real.log N := div_nonneg hYpos.le hlogNpos.le); (have hcoef : (9/1000000000 : ℝ) ≤ 1/100000000 := by norm_num); rw [show (9/1000000000 : ℝ) * Y / Real.log N = (9/1000000000 : ℝ) * (Y / Real.log N) by ring, show (1/100000000 : ℝ) * Y / Real.log N = (1/100000000 : ℝ) * (Y / Real.log N) by ring]; exact mul_le_mul_of_nonneg_right hcoef hYlog_nonneg); (have h2 : (1/100000000 : ℝ) * Y / Real.log N ≤ (1/100000000 : ℝ) * Y / Real.log Y := by (have hYnn : 0 ≤ Y := hYpos.le); (have hdiv : Y / Real.log N ≤ Y / Real.log Y := div_le_div_of_nonneg_left hYnn hlogYpos hlogY_le); (have := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ) ≤ 1/100000000)); simpa [mul_assoc, mul_div_assoc] using this); rw [htarget]; exact hTotal.trans (hsum_small.trans (h1.trans h2))); exact hfinal
  exact Filter.eventually_atTop.mp hEv
private theorem low_high_B_bounds_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) :
    ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
      let Y : ℝ := localization N ε
      let zlo : ℝ := Y ^ delta ε
      let zhi : ℝ := Y ^ (16 / 135 : ℝ)
      let L0 : ℝ := Y ^ (119 / 135 : ℝ)
      let U : ℝ := Y ^ (1 - delta ε)
      let gM : ℕ → ℕ := fun m =>
        ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
      let Sset : ℕ → Finset ℕ := fun m =>
        m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
      let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
      let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
      let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
      let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
      let Llow : ℕ → ℝ := fun a =>
        ∑ l ∈ a.primeFactors.filter (fun l : ℕ => (l:ℝ) < zlo), vC (a / l)
      let Lhigh : ℕ → ℝ := fun a =>
        ∑ l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), vC (a / l)
      (|∑ a ∈ sourceSet true N Y n 1, Llow a| ≤ 0.000000005 * Y / Real.log Y ∧
       |∑ a ∈ sourceSet true N Y n 1, Lhigh a| ≤ 0.000000005 * Y / Real.log Y) := by
  obtain ⟨C1,x1,hC1,hx1,hbs1⟩ := rough_sieve1_k7q2; (have hεsmall : ε ≤ 1/1000 := by (have hc : (16/135:ℝ)^3/8 ≤ 1/1000 := by norm_num); linarith); obtain ⟨T0,hT0⟩ := window_threshold_k7q2 ε hε hεsmall
  have hW : ∀ᶠ N : ℝ in Filter.atTop, (2 ≤ N ∧ 2 * localization N ε + windowLength N ε ≤ N ∧
      1 < localization N ε ∧ 16 ≤ Real.log N ∧ windowLength N ε ≤ localization N ε) :=
    Filter.eventually_atTop.mpr ⟨T0, hT0⟩
  (have hLogHuge : ∀ᶠ N : ℝ in Filter.atTop, (10:ℝ)^6 ≤ Real.log N := by rw [Filter.eventually_atTop]; refine ⟨Real.exp ((10:ℝ)^6), fun N hN => ?_⟩; (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h); (have hcYpos : 0 < 7/12 + ε := by linarith); (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hδcut8 := delta_le_eight_135_k7q2 ε hε hε0)
  have hPowX1Low : ∀ᶠ N : ℝ in Filter.atTop,
      x1 * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * (1 - delta ε)) :=
    eventually_pow_le_k7q2 0 ((7/12+ε)*(1 - delta ε)) x1 1 (by linarith) (by norm_num)
      (by nlinarith [hε, hδcut8])
  have hPowX1High : ∀ᶠ N : ℝ in Filter.atTop,
      (2*x1) * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * (119/135)) :=
    eventually_pow_le_k7q2 0 ((7/12+ε)*(119/135)) (2*x1) 1 (by positivity) (by norm_num)
      (by nlinarith)
  (have hPowHighZlo : ∀ᶠ N : ℝ in Filter.atTop, (2:ℝ) * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * (119/135 - 4*delta ε)) := by (have hbpos : 0 < (7/12+ε) * (119/135 - 4*delta ε) := by (have hpos2 : (0:ℝ) < 119/135 - 4*delta ε := by nlinarith [hδcut8]); positivity); exact eventually_pow_le_k7q2 0 ((7/12+ε)*(119/135 - 4*delta ε)) 2 1 (by norm_num) (by norm_num) hbpos); (have hPowZlo : ∀ᶠ N : ℝ in Filter.atTop, (100:ℝ) * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * delta ε) := eventually_pow_le_k7q2 0 ((7/12+ε)*delta ε) 100 1 (by norm_num) (by norm_num) (by nlinarith))
  set Cpi : ℝ := 2 * Real.log 4 + 4 with hCpi_def
  have hCpi_pos : 0 < Cpi := by rw [hCpi_def]; (have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)); linarith
  set Clow : ℝ := 56 * C1 * Cpi / (delta ε)^2 with hClow_def
  set Chigh : ℝ := 28 * C1 * Cpi * (135/8) / delta ε with hChigh_def
  have hClow_pos : 0 < Clow := by
    rw [hClow_def]; apply div_pos
    · exact mul_pos (mul_pos (by norm_num) hC1) hCpi_pos
    · exact pow_pos hδpos 2
  have hChigh_pos : 0 < Chigh := by
    rw [hChigh_def]; apply div_pos
    · exact mul_pos (mul_pos (mul_pos (by norm_num) hC1) hCpi_pos) (by norm_num)
    · exact hδpos
  (have hLowTol : ∀ᶠ N : ℝ in Filter.atTop, 2 * Clow / (Real.log N)^1 ≤ (5/1000000000 : ℝ) := by (have h := eventually_div_log_pow_le_k7q2 1 (by norm_num) (2 * Clow) (5/1000000000) (by positivity) (by norm_num)); simpa using h); (have hHighTol : ∀ᶠ N : ℝ in Filter.atTop, 2 * Chigh / (Real.log N)^1 ≤ (5/1000000000 : ℝ) := by (have h := eventually_div_log_pow_le_k7q2 1 (by norm_num) (2 * Chigh) (5/1000000000) (by positivity) (by norm_num)); simpa using h)
  have hEv : ∀ᶠ N : ℝ in Filter.atTop, ∀ n ∈ window N ε, let Y : ℝ := localization N ε; let zlo : ℝ := Y ^ delta ε; let zhi : ℝ := Y ^ (16 / 135 : ℝ); let L0 : ℝ := Y ^ (119 / 135 : ℝ); let U : ℝ := Y ^ (1 - delta ε); let gM : ℕ → ℕ := fun m => ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card; let Sset : ℕ → Finset ℕ := fun m => m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi); let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ); let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U; let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1); let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0; let Llow : ℕ → ℝ := fun a => ∑ l ∈ a.primeFactors.filter (fun l : ℕ => (l:ℝ) < zlo), vC (a / l); let Lhigh : ℕ → ℝ := fun a => ∑ l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), vC (a / l); (|∑ a ∈ sourceSet true N Y n 1, Llow a| ≤ 0.000000005 * Y / Real.log Y ∧ |∑ a ∈ sourceSet true N Y n 1, Lhigh a| ≤ 0.000000005 * Y / Real.log Y) := by
    filter_upwards [hW, hLogHuge, hPowX1Low, hPowX1High, hPowHighZlo, hPowZlo, hLowTol, hHighTol] with N hW hLogHuge hPowX1Low hPowX1High hPowHighZlo hPowZlo hLowTol hHighTol; intro n hn; intro Y zlo zhi L0 U gM Sset RP InI theta vC Llow Lhigh; rcases hW with ⟨hN2, hsmallN, hY1raw, hlog16, hAYraw⟩; (have hYdef : Y = localization N ε := rfl); (have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hN2); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < Y := by simpa [hYdef] using hY1raw); (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hYlarge : (2:ℝ)^15 < Y := by (have hExpN : N ^ (1/4:ℝ) = Real.exp ((Real.log N)/4) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf); (have hY_ge : N ^ (1/4:ℝ) ≤ Y := by rw [hYdef]; unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hExp : Real.exp 250000 ≤ N ^ (1/4:ℝ) := by rw [hExpN]; apply Real.exp_le_exp.mpr; linarith); (have hbig : (2:ℝ)^15 < Real.exp 250000 := by (have := Real.add_one_le_exp 250000); (have hnum : (2:ℝ)^15 < 250001 := by norm_num); linarith); linarith); (have hzlo_ge100 : 100 ≤ zlo := by (have h := hPowZlo); simp only [Real.rpow_zero, mul_one] at h; (have hEq : N ^ ((7/12+ε)*delta ε) = zlo := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rw [hEq] at h; simpa using h); (have hzlo_pos : 0 < zlo := by linarith); (have hzlo_gt2 : 2 < zlo := by (have : (2:ℝ) ≤ zlo := le_trans (by norm_num : (2:ℝ) ≤ 100) hzlo_ge100); linarith); (have hzhi_pos : 0 < zhi := by dsimp only [zhi]; exact Real.rpow_pos_of_pos hYpos _); (have hzlo_le_zhi : zlo ≤ zhi := by dsimp only [zlo, zhi]; apply Real.rpow_le_rpow_of_exponent_le hY1.le; linarith [hδcut8]); (have hzhi_ge100 : 100 ≤ zhi := le_trans hzlo_ge100 hzlo_le_zhi); (have hL0pos : 0 < L0 := by dsimp only [L0]; exact Real.rpow_pos_of_pos hYpos _); (have hUpos : 0 < U := by dsimp only [U]; exact Real.rpow_pos_of_pos hYpos _); (have hzlo_mul_U : zlo * U = Y := by dsimp only [zlo, U]; rw [← Real.rpow_add hYpos]; norm_num); (have hzhi_mul_L0 : zhi * L0 = Y := by dsimp only [zhi, L0]; rw [← Real.rpow_add hYpos]; norm_num); (have hlogY_pos : 0 < Real.log Y := Real.log_pos hY1); (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogzlo_eq : Real.log zlo = delta ε * Real.log Y := by dsimp only [zlo]; rw [Real.log_rpow hYpos]); (have hlogzhi_eq : Real.log zhi = (16/135 : ℝ) * Real.log Y := by dsimp only [zhi]; rw [Real.log_rpow hYpos]); (have hzlo_mul_log : zlo = Y ^ delta ε := rfl); (have hlogY_le : Real.log Y ≤ Real.log N := by rw [hYdef]; unfold localization; rw [Real.log_rpow hNpos]; (have he : 7/12 + ε ≤ 1 := by linarith); nlinarith [Real.log_pos hN1]); (have hlogY_ge_half : Real.log N / 2 ≤ Real.log Y := by (have hcoef : (1/2 : ℝ) ≤ 7/12 + ε := by (have h1 : (1/2 : ℝ) ≤ 7/12 := by norm_num); exact le_trans h1 (le_add_of_nonneg_right hε.le)); (have hlog_eq : Real.log Y = (7/12 + ε) * Real.log N := by rw [hYdef]; unfold localization; rw [Real.log_rpow hNpos]); rw [hlog_eq]; (have := mul_le_mul_of_nonneg_right hcoef hlogNpos.le); (have heq : ((1/2:ℝ) * Real.log N) = Real.log N / 2 := by ring); linarith); (have hzlo_Npow : zlo = N ^ ((7/12+ε) * delta ε) := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hzhi_Npow : zhi = N ^ ((7/12+ε) * (16/135)) := by dsimp only [zhi]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hY_Npow : Y = N ^ (7/12+ε) := by rw [hYdef]; unfold localization; rfl); (have hx1_le_U : x1 ≤ U := by (have h := hPowX1Low); simp only [Real.rpow_zero, mul_one, one_mul] at h; (have hEq : N ^ ((7/12+ε)*(1 - delta ε)) = U := by dsimp only [U]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rwa [hEq] at h); (have h2x1_le_L0 : 2 * x1 ≤ L0 := by (have h := hPowX1High); simp only [Real.rpow_zero, mul_one, one_mul] at h; (have hEq : N ^ ((7/12+ε)*(119/135)) = L0 := by dsimp only [L0]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rwa [hEq] at h); (have hHighZlo_ge2 : 2 ≤ Y ^ (119/135 - 4*delta ε) := by (have h := hPowHighZlo); simp only [Real.rpow_zero, mul_one, one_mul] at h; (have hEq : N ^ ((7/12+ε)*(119/135 - 4*delta ε)) = Y ^ (119/135 - 4*delta ε) := by rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rwa [hEq] at h); (have hvC : ∀ m, 0 ≤ vC m ∧ vC m ≤ 28 := by intro m; (have h := vC_bounds_k7q2 ε Y hε hY1 hYlarge m); simpa only [Sset, RP, InI, theta, vC, gM, zlo, zhi, L0, U] using h); (have hS0B_pos : ∀ a ∈ sourceSet true N Y n 1, 0 < a := by intro a ha; (have hspec := (sourceSet_true_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hYlt, hle2Y⟩; omega); (have hS0B_le_n : ∀ a ∈ sourceSet true N Y n 1, a ≤ n := by intro a ha; (have hspec := (sourceSet_true_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hYlt, hle2Y⟩; exact hle_n); (have hS0B_lt : ∀ a ∈ sourceSet true N Y n 1, Y < (a:ℝ) ∧ (a:ℝ) ≤ 2 * Y := by intro a ha; (have hspec := (sourceSet_true_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hYlt, hle2Y⟩; exact ⟨hYlt, hle2Y⟩); (have hsqrt4 : ∀ x : ℝ, 0 ≤ x → zlo ^ 4 ≤ x → zlo ≤ x ^ (1/4 : ℝ) := by intro x hx hle; (have hzloeq : (zlo ^ 4) ^ (1/4 : ℝ) = zlo := by rw [← Real.rpow_natCast zlo 4, ← Real.rpow_mul hzlo_pos.le]; norm_num); (have h := Real.rpow_le_rpow (pow_nonneg hzlo_pos.le 4) hle (by norm_num : (0:ℝ) ≤ 1/4)); rwa [hzloeq] at h); (have hzlo_pow4 : zlo ^ 4 = Y ^ (4 * delta ε) := by dsimp only [zlo]; rw [← Real.rpow_natCast (Y ^ delta ε) 4, ← Real.rpow_mul hYpos.le]; congr 1; ring); (have hzlo4_le_U : zlo ^ 4 ≤ U := by rw [hzlo_pow4]; dsimp only [U]; apply Real.rpow_le_rpow_of_exponent_le hY1.le; nlinarith [hδcut8]); (have hzlo4_le_L0half : zlo ^ 4 ≤ L0 / 2 := by rw [hzlo_pow4]; (have hY4pos : 0 < Y ^ (4 * delta ε) := Real.rpow_pos_of_pos hYpos _); (have hmul := mul_le_mul_of_nonneg_right hHighZlo_ge2 hY4pos.le); (have hLHS : (2:ℝ) * Y ^ (4*delta ε) = 2 * Y ^ (4 * delta ε) := rfl); (have hYpow_eq : Y ^ (119/135 - 4*delta ε) * Y ^ (4*delta ε) = L0 := by dsimp only [L0]; rw [← Real.rpow_add hYpos]; congr 1; ring); rw [hLHS] at hmul; (have := hmul.trans_eq hYpow_eq); linarith)
    have hLowB : |∑ a ∈ sourceSet true N Y n 1, Llow a| ≤ 0.000000005 * Y / Real.log Y := by
      (let S0B : Finset ℕ := sourceSet true N Y n 1); (let Plo : Finset ℕ := (range (n + 1)).filter (fun l : ℕ => l.Prime ∧ (l:ℝ) < zlo)); (have hmemPlo : ∀ l ∈ Plo, l.Prime ∧ (l:ℝ) < zlo := by intro l hl; simp only [Plo, mem_filter, mem_range] at hl; exact ⟨hl.2.1, hl.2.2⟩); (have hswap := sum_primeFactors_swap_k7q2 S0B vC n (fun l : ℕ => (l:ℝ) < zlo) hS0B_pos hS0B_le_n); (have hLlow_eq : (∑ a ∈ S0B, Llow a) = ∑ l ∈ Plo, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0 := by dsimp only [S0B, Plo, Llow]; exact hswap)
      have hinner_zero : ∀ l ∈ Plo, ¬ (zlo / 2 < (l:ℝ)) → (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) = 0 := by
        intro l hl hhalf; apply Finset.sum_eq_zero; intro a ha; by_cases hdvd : l ∣ a
        · rw [if_pos hdvd]; by_contra hvne; (have hlp : l.Prime := (hmemPlo l hl).1); (have hltzlo : (l:ℝ) < zlo := (hmemPlo l hl).2); (have hlpos : 0 < l := hlp.pos); (have haS : a ∈ S0B := ha); (have hab := hS0B_lt a haS); (have hcond : RP (a / l) ∧ InI (a / l) := by dsimp only [vC] at hvne; by_contra hnot; rw [if_neg hnot] at hvne; exact hvne rfl); (have hmle : ((a / l : ℕ) : ℝ) ≤ 2 * U := hcond.2.2); (have hcast : ((a / l : ℕ) : ℝ) = (a:ℝ)/(l:ℝ) := Nat.cast_div hdvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); (have hmul : (l:ℝ) * ((a / l : ℕ) : ℝ) = (a:ℝ) := by rw [hcast, mul_div_cancel₀ _ (by exact_mod_cast hlpos.ne')]); (have hl_le : (l:ℝ) ≤ zlo / 2 := le_of_not_gt hhalf); (have hle1 : (l:ℝ) * ((a / l : ℕ) : ℝ) ≤ (zlo / 2) * (2 * U) := by apply mul_le_mul hl_le hmle (by linarith [hL0pos, hmle]) (by linarith [hzlo_pos])); (have hzU : (zlo / 2) * (2 * U) = Y := by rw [← hzlo_mul_U]; ring); rw [hzU] at hle1; linarith [hab.1]
        · rw [if_neg hdvd]
      have hinner_bound : ∀ l ∈ Plo, zlo / 2 < (l:ℝ) → (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) ≤ 28 * C1 * (Y / (l:ℝ)) / Real.log zlo := by
        intro l hl hhalf; (have hlp : l.Prime := (hmemPlo l hl).1); (have hltzlo : (l:ℝ) < zlo := (hmemPlo l hl).2); (have hlpos : 0 < l := hlp.pos); (have hlRpos : 0 < (l:ℝ) := by exact_mod_cast hlpos); (let x : ℝ := Y / (l:ℝ)); (let R : Finset ℕ := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ => RP k)); (have hmap : ∀ a ∈ S0B, l ∣ a → vC (a / l) ≠ 0 → a / l ∈ R := by intro a ha hdvd hvne; (have hcond : RP (a / l) ∧ InI (a / l) := by dsimp only [vC] at hvne; by_contra hnot; rw [if_neg hnot] at hvne; exact hvne rfl); (have hab := hS0B_lt a ha); (have hcast : ((a / l : ℕ) : ℝ) = (a:ℝ)/(l:ℝ) := Nat.cast_div hdvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); (have hmgt : x < ((a / l : ℕ) : ℝ) := by dsimp only [x]; rw [hcast]; exact div_lt_div_of_pos_right hab.1 hlRpos); (have hmle : ((a / l : ℕ) : ℝ) ≤ 2 * x := by dsimp only [x]; rw [hcast]; (have : (a:ℝ) ≤ 2 * Y := hab.2); (have h1 : (a:ℝ)/(l:ℝ) ≤ (2*Y)/(l:ℝ) := div_le_div_of_nonneg_right this hlRpos.le); (have h2 : (2*Y)/(l:ℝ) = 2 * (Y/(l:ℝ)) := by field_simp [hlRpos.ne']); linarith); dsimp only [R]; rw [mem_filter, mem_Ioc]; refine ⟨⟨?_, Nat.le_floor hmle⟩, hcond.1⟩; (have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by dsimp only [x]; positivity)); (have : (⌊x⌋₊ : ℝ) < ((a / l : ℕ) : ℝ) := lt_of_le_of_lt hfloor hmgt); exact_mod_cast this); (have hdiv_bound := sum_div_le_card_k7q2 S0B R vC l hlpos hvC hmap); (have hx_ge_x1 : x1 ≤ x := by (have hx_gt_U : U < x := by dsimp only [x]; (have h1 : U = Y / zlo := by rw [← hzlo_mul_U]; field_simp [hzlo_pos.ne']); rw [h1]; apply div_lt_div_of_pos_left hYpos hlRpos hltzlo); linarith); (have hz4_le_x : zlo ^ 4 ≤ x := by (have hx_gt_U : U < x := by dsimp only [x]; (have h1 : U = Y / zlo := by rw [← hzlo_mul_U]; field_simp [hzlo_pos.ne']); rw [h1]; apply div_lt_div_of_pos_left hYpos hlRpos hltzlo); linarith [hzlo4_le_U]); (have hxpos : 0 ≤ x := by dsimp only [x]; positivity); (have hz4quart := hsqrt4 x hxpos hz4_le_x); (have hbs := hbs1 x zlo hx_ge_x1 hzlo_gt2 hz4quart)
        calc (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0)
            ≤ 28 * (R.card : ℝ) := hdiv_bound
          _ ≤ 28 * (C1 * x / Real.log zlo) := mul_le_mul_of_nonneg_left hbs (by norm_num)
          _ = 28 * C1 * (Y / (l:ℝ)) / Real.log zlo := by
              dsimp only [x]; field_simp [hlRpos.ne']
      (let Plo2 : Finset ℕ := Plo.filter (fun l : ℕ => zlo / 2 < (l:ℝ))); (have hmemPlo2 : ∀ l ∈ Plo2, l.Prime ∧ (l:ℝ) < zlo := by intro l hl; simp only [Plo2, mem_filter] at hl; exact hmemPlo l hl.1); (have hmemPlo2half : ∀ l ∈ Plo2, zlo / 2 < (l:ℝ) := by intro l hl; simp only [Plo2, mem_filter] at hl; exact hl.2); (have hsplit_l : (∑ l ∈ Plo, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) = ∑ l ∈ Plo2, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0 := by rw [← Finset.sum_filter_add_sum_filter_not Plo (fun l : ℕ => zlo / 2 < (l:ℝ))]; (have hz : ∑ l ∈ Plo.filter (fun l : ℕ => ¬ zlo / 2 < (l:ℝ)), (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) = 0 := by apply Finset.sum_eq_zero; intro l hl; rw [mem_filter] at hl; exact hinner_zero l hl.1 hl.2); rw [hz, add_zero]); (have hsum_scaled : (∑ l ∈ Plo2, 28 * C1 * (Y / (l:ℝ)) / Real.log zlo) = (28 * C1 * Y / Real.log zlo) * (∑ l ∈ Plo2, (1:ℝ)/(l:ℝ)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l hl; field_simp)
      have hsum_l : (∑ l ∈ Plo2, (1:ℝ)/(l:ℝ)) ≤ 2 * Cpi / (delta ε * Real.log Y) := by
        (have hcard_upper : (Plo2.card : ℝ) ≤ Cpi * zlo / Real.log zlo := by (have hb : (1:ℝ) < zlo := by linarith); (have h := prime_interval_card_upper_k7q2 Plo2 zlo hb (by intro l hl; exact ⟨(hmemPlo2 l hl).1, le_of_lt (hmemPlo2 l hl).2⟩)); simpa [hCpi_def] using h); (have hterm : ∀ l ∈ Plo2, (1:ℝ)/(l:ℝ) ≤ 2 / zlo := by intro l hl; (have hhalf : zlo / 2 < (l:ℝ) := hmemPlo2half l hl); (have hlpos : 0 < (l:ℝ) := by (have hlp : l.Prime := (hmemPlo2 l hl).1); exact_mod_cast hlp.pos); rw [div_le_div_iff₀ hlpos hzlo_pos]; linarith)
        have h1 : (∑ l ∈ Plo2, (1:ℝ)/(l:ℝ)) ≤ (Plo2.card : ℝ) * (2 / zlo) := by
          calc ∑ l ∈ Plo2, (1:ℝ)/(l:ℝ) ≤ ∑ _l ∈ Plo2, (2 / zlo) :=
                Finset.sum_le_sum hterm
            _ = (Plo2.card : ℝ) * (2 / zlo) := by rw [Finset.sum_const, nsmul_eq_mul]
        (have h2 : (Plo2.card : ℝ) * (2 / zlo) ≤ (Cpi * zlo / Real.log zlo) * (2 / zlo) := by apply mul_le_mul_of_nonneg_right hcard_upper (by positivity)); (have h3 : (Cpi * zlo / Real.log zlo) * (2 / zlo) = 2 * Cpi / Real.log zlo := by field_simp [hzlo_pos.ne', (Real.log_pos (by linarith : (1:ℝ) < zlo)).ne']); rw [h3, hlogzlo_eq] at h2; exact h1.trans h2
      have hrealsum : (∑ l ∈ Plo2, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) ≤ (28 * C1 * Y / Real.log zlo) * (2 * Cpi / (delta ε * Real.log Y)) := by
        (have h1 : (∑ l ∈ Plo2, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) ≤ ∑ l ∈ Plo2, (28 * C1 * (Y / (l:ℝ)) / Real.log zlo) := by apply Finset.sum_le_sum; intro l hl; exact hinner_bound l (mem_filter.mp hl).1 (hmemPlo2half l hl)); rw [hsum_scaled] at h1
        have hnonneg : 0 ≤ 28 * C1 * Y / Real.log zlo := by
          apply div_nonneg
          · exact mul_nonneg (mul_nonneg (by norm_num) hC1.le) hYpos.le
          · exact (Real.log_pos (by linarith : (1:ℝ) < zlo)).le
        exact h1.trans (mul_le_mul_of_nonneg_left hsum_l hnonneg)
      (have hLlow_abs : |∑ a ∈ S0B, Llow a| = ∑ a ∈ S0B, Llow a := by rw [abs_of_nonneg]; apply Finset.sum_nonneg; intro a ha; dsimp only [Llow]; apply Finset.sum_nonneg; intro l hl; exact (hvC (a / l)).1); (have hLlow_le : (∑ a ∈ S0B, Llow a) ≤ Clow * Y / (Real.log Y)^2 := by rw [hLlow_eq, hsplit_l]; rw [hlogzlo_eq] at hrealsum; refine hrealsum.trans ?_; (have hpos : 0 ≤ 28 * C1 * Y / (delta ε) * (2 * Cpi / delta ε) := by (have hC1nn : 0 ≤ C1 := hC1.le); positivity); (have hEq1 : (28 * C1 * Y / (delta ε * Real.log Y)) * (2 * Cpi / (delta ε * Real.log Y)) = (28 * C1 * Y * (2 * Cpi) / (delta ε)^2) / (Real.log Y)^2 := by field_simp [hδpos.ne', hlogY_pos.ne']); (have hClow_eq : Clow = 56 * C1 * Cpi / (delta ε)^2 := hClow_def); (have h2 : (28 * C1 * Y * (2 * Cpi) / (delta ε)^2) / (Real.log Y)^2 = Clow * Y / (Real.log Y)^2 := by rw [hClow_def]; field_simp [hδpos.ne']; norm_num); exact le_of_eq (hEq1.trans h2)); (have hfinalLow : |∑ a ∈ S0B, Llow a| ≤ 0.000000005 * Y / Real.log Y := by rw [hLlow_abs]; refine hLlow_le.trans ?_; (have h1 : Clow * Y / (Real.log Y)^2 = (Clow / Real.log Y) * (Y / Real.log Y) := by field_simp [hlogY_pos.ne']); rw [h1]; (have hrat : Clow / Real.log Y ≤ (5/1000000000 : ℝ) := by (have h := hLowTol); simp only [pow_one] at h; (have hle : Clow / Real.log Y ≤ 2 * Clow / Real.log N := by (have h1 : Clow / Real.log Y = Clow * (Real.log Y)⁻¹ := by rw [div_eq_mul_inv]); (have h2 : Clow * (Real.log Y)⁻¹ ≤ Clow * (2 / Real.log N) := by apply mul_le_mul_of_nonneg_left _ hClow_pos.le; (have hposhalf : (0:ℝ) < Real.log N / 2 := by linarith); (have hone := one_div_le_one_div_of_le hposhalf hlogY_ge_half); (have heq : 1 / (Real.log N / 2) = 2 / Real.log N := by field_simp [hlogNpos.ne']); rw [heq] at hone; (have hleft : (Real.log Y)⁻¹ = 1 / Real.log Y := by rw [one_div]); rw [hleft]; exact hone); (have h3 : 2 * Clow / Real.log N = Clow * (2 / Real.log N) := by ring); linarith); exact le_trans hle h); (have hYlog_nonneg : 0 ≤ Y / Real.log Y := div_nonneg hYpos.le hlogY_pos.le); (have := mul_le_mul_of_nonneg_right hrat hYlog_nonneg); (have hnum : (5/1000000000 : ℝ) = 0.000000005 := by norm_num); rw [hnum] at this; simpa [mul_div_assoc] using this); exact hfinalLow
    have hHighB : |∑ a ∈ sourceSet true N Y n 1, Lhigh a| ≤ 0.000000005 * Y / Real.log Y := by
      (let S0B : Finset ℕ := sourceSet true N Y n 1); (let Phigh : Finset ℕ := (range (n + 1)).filter (fun l : ℕ => l.Prime ∧ ¬ (l:ℝ) < zhi)); (have hmemPhigh : ∀ l ∈ Phigh, l.Prime ∧ ¬ (l:ℝ) < zhi := by intro l hl; simp only [Phigh, mem_filter, mem_range] at hl; exact ⟨hl.2.1, hl.2.2⟩); (have hswap := sum_primeFactors_swap_k7q2 S0B vC n (fun l : ℕ => ¬ (l:ℝ) < zhi) hS0B_pos hS0B_le_n); (have hLhigh_eq : (∑ a ∈ S0B, Lhigh a) = ∑ l ∈ Phigh, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0 := by dsimp only [S0B, Phigh, Lhigh]; exact hswap)
      have hinner_zero : ∀ l ∈ Phigh, ¬ ((l:ℝ) < 2 * zhi) → (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) = 0 := by
        intro l hl hge; apply Finset.sum_eq_zero; intro a ha; by_cases hdvd : l ∣ a
        · rw [if_pos hdvd]; by_contra hvne; (have hlp : l.Prime := (hmemPhigh l hl).1); (have hlzhi : zhi ≤ (l:ℝ) := le_of_not_gt (hmemPhigh l hl).2); (have hlpos : 0 < l := hlp.pos); (have hlRpos : 0 < (l:ℝ) := by exact_mod_cast hlpos); (have hab := hS0B_lt a ha); (have hcond : RP (a / l) ∧ InI (a / l) := by dsimp only [vC] at hvne; by_contra hnot; rw [if_neg hnot] at hvne; exact hvne rfl); (have hmgt : L0 < ((a / l : ℕ) : ℝ) := hcond.2.1); (have hcast : ((a / l : ℕ) : ℝ) = (a:ℝ)/(l:ℝ) := Nat.cast_div hdvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); (have hmul : (l:ℝ) * ((a / l : ℕ) : ℝ) = (a:ℝ) := by rw [hcast, mul_div_cancel₀ _ hlRpos.ne']); (have hl_ge : 2 * zhi ≤ (l:ℝ) := le_of_not_gt hge); (have hprod_ge : 2 * Y < (l:ℝ) * ((a / l : ℕ) : ℝ) := by (have h1 : (2 * zhi) * L0 < (l:ℝ) * ((a / l : ℕ) : ℝ) := by (have hmul_le : (2*zhi) * L0 ≤ (l:ℝ) * L0 := mul_le_mul_of_nonneg_right hl_ge hL0pos.le); (have hmul_lt : (l:ℝ) * L0 < (l:ℝ) * ((a / l : ℕ) : ℝ) := mul_lt_mul_of_pos_left hmgt hlRpos); exact lt_of_le_of_lt hmul_le hmul_lt); (have h2 : (2 * zhi) * L0 = 2 * Y := by rw [← hzhi_mul_L0]; ring); linarith); rw [hmul] at hprod_ge; linarith [hab.2]
        · rw [if_neg hdvd]
      have hinner_bound : ∀ l ∈ Phigh, (l:ℝ) < 2 * zhi → (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) ≤ 28 * C1 * (Y / (l:ℝ)) / Real.log zlo := by
        intro l hl hl2; (have hlp : l.Prime := (mem_filter.mp hl).2.1); (have hlzhi : zhi ≤ (l:ℝ) := le_of_not_gt (mem_filter.mp hl).2.2); (have hlpos : 0 < l := hlp.pos); (have hlRpos : 0 < (l:ℝ) := by exact_mod_cast hlpos); (let x : ℝ := Y / (l:ℝ)); (let R : Finset ℕ := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ => RP k)); (have hmap : ∀ a ∈ S0B, l ∣ a → vC (a / l) ≠ 0 → a / l ∈ R := by intro a ha hdvd hvne; (have hcond : RP (a / l) ∧ InI (a / l) := by dsimp only [vC] at hvne; by_contra hnot; rw [if_neg hnot] at hvne; exact hvne rfl); (have hab := hS0B_lt a ha); (have hcast : ((a / l : ℕ) : ℝ) = (a:ℝ)/(l:ℝ) := Nat.cast_div hdvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); (have hmgt : x < ((a / l : ℕ) : ℝ) := by dsimp only [x]; rw [hcast]; exact div_lt_div_of_pos_right hab.1 hlRpos); (have hmle : ((a / l : ℕ) : ℝ) ≤ 2 * x := by dsimp only [x]; rw [hcast]; (have : (a:ℝ) ≤ 2 * Y := hab.2); (have h1 : (a:ℝ)/(l:ℝ) ≤ (2*Y)/(l:ℝ) := div_le_div_of_nonneg_right this hlRpos.le); (have h2 : (2*Y)/(l:ℝ) = 2 * (Y/(l:ℝ)) := by field_simp [hlRpos.ne']); linarith); dsimp only [R]; rw [mem_filter, mem_Ioc]; refine ⟨⟨?_, Nat.le_floor hmle⟩, hcond.1⟩; (have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by dsimp only [x]; positivity)); (have : (⌊x⌋₊ : ℝ) < ((a / l : ℕ) : ℝ) := lt_of_le_of_lt hfloor hmgt); exact_mod_cast this); (have hdiv_bound := sum_div_le_card_k7q2 S0B R vC l hlpos hvC hmap); (have hx_ge_x1 : x1 ≤ x := by (have hx_gt : L0 / 2 < x := by dsimp only [x]; (have h1 : L0 / 2 = Y / (2 * zhi) := by rw [← hzhi_mul_L0]; field_simp [hzhi_pos.ne']); rw [h1]; (have h2 : Y / (2 * zhi) < Y / (l:ℝ) := by rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 2*zhi) hlRpos]; nlinarith [hYpos, hl2]); exact h2); linarith); (have hz4_le_x : zlo ^ 4 ≤ x := by (have hx_gt : L0 / 2 < x := by dsimp only [x]; (have h1 : L0 / 2 = Y / (2 * zhi) := by rw [← hzhi_mul_L0]; field_simp [hzhi_pos.ne']); rw [h1]; (have h2 : Y / (2 * zhi) < Y / (l:ℝ) := by rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 2*zhi) hlRpos]; nlinarith [hYpos, hl2]); exact h2); linarith [hzlo4_le_L0half]); (have hxpos : 0 ≤ x := by dsimp only [x]; positivity); (have hz4quart := hsqrt4 x hxpos hz4_le_x); (have hbs := hbs1 x zlo hx_ge_x1 hzlo_gt2 hz4quart)
        calc (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0)
            ≤ 28 * (R.card : ℝ) := hdiv_bound
          _ ≤ 28 * (C1 * x / Real.log zlo) := mul_le_mul_of_nonneg_left hbs (by norm_num)
          _ = 28 * C1 * (Y / (l:ℝ)) / Real.log zlo := by
              dsimp only [x]; field_simp [hlRpos.ne']
      (let Phigh2 : Finset ℕ := Phigh.filter (fun l : ℕ => (l:ℝ) < 2 * zhi)); (have hmemPhigh2 : ∀ l ∈ Phigh2, l.Prime ∧ ¬ (l:ℝ) < zhi := by intro l hl; simp only [Phigh2, mem_filter] at hl; exact hmemPhigh l hl.1); (have hmemPhigh2lt : ∀ l ∈ Phigh2, (l:ℝ) < 2 * zhi := by intro l hl; simp only [Phigh2, mem_filter] at hl; exact hl.2); (have hsplit_l : (∑ l ∈ Phigh, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) = ∑ l ∈ Phigh2, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0 := by rw [← Finset.sum_filter_add_sum_filter_not Phigh (fun l : ℕ => (l:ℝ) < 2 * zhi)]; (have hz : ∑ l ∈ Phigh.filter (fun l : ℕ => ¬ (l:ℝ) < 2 * zhi), (∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) = 0 := by apply Finset.sum_eq_zero; intro l hl; rw [mem_filter] at hl; exact hinner_zero l hl.1 hl.2); rw [hz, add_zero]); (have hsum_scaled : (∑ l ∈ Phigh2, 28 * C1 * (Y / (l:ℝ)) / Real.log zlo) = (28 * C1 * Y / Real.log zlo) * (∑ l ∈ Phigh2, (1:ℝ)/(l:ℝ)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l hl; field_simp)
      have hsum_l : (∑ l ∈ Phigh2, (1:ℝ)/(l:ℝ)) ≤ Cpi * (135/8) / Real.log Y := by
        (have hcard_upper : (Phigh2.card : ℝ) ≤ Cpi * (2 * zhi) / Real.log (2 * zhi) := by (have hb : (1:ℝ) < 2 * zhi := by linarith); (have h := prime_interval_card_upper_k7q2 Phigh2 (2 * zhi) hb (by intro l hl; exact ⟨(hmemPhigh2 l hl).1, le_of_lt (hmemPhigh2lt l hl)⟩)); simpa [hCpi_def] using h); (have hlog2zhi_ge : Real.log zhi ≤ Real.log (2 * zhi) := Real.log_le_log hzhi_pos (by linarith)); (have hlog2zhi_pos : 0 < Real.log (2 * zhi) := Real.log_pos (by linarith)); (have hcard_upper2 : (Phigh2.card : ℝ) ≤ Cpi * (2 * zhi) / Real.log zhi := by (have h1 : Cpi * (2 * zhi) / Real.log (2 * zhi) ≤ Cpi * (2 * zhi) / Real.log zhi := div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith : (1:ℝ) < zhi)) hlog2zhi_ge); exact hcard_upper.trans h1); (have hterm : ∀ l ∈ Phigh2, (1:ℝ)/(l:ℝ) ≤ 1 / zhi := by intro l hl; (have hlzhi : zhi ≤ (l:ℝ) := le_of_not_gt (hmemPhigh2 l hl).2); (have hlpos : 0 < (l:ℝ) := by (have hlp : l.Prime := (hmemPhigh2 l hl).1); exact_mod_cast hlp.pos); rw [div_le_div_iff₀ hlpos hzhi_pos]; linarith)
        have h1 : (∑ l ∈ Phigh2, (1:ℝ)/(l:ℝ)) ≤ (Phigh2.card : ℝ) * (1 / zhi) := by
          calc ∑ l ∈ Phigh2, (1:ℝ)/(l:ℝ) ≤ ∑ _l ∈ Phigh2, (1 / zhi) :=
                Finset.sum_le_sum hterm
            _ = (Phigh2.card : ℝ) * (1 / zhi) := by rw [Finset.sum_const, nsmul_eq_mul]
        (have h2 : (Phigh2.card : ℝ) * (1 / zhi) ≤ (Cpi * (2 * zhi) / Real.log zhi) * (1 / zhi) := by apply mul_le_mul_of_nonneg_right hcard_upper2 (by positivity)); (have h3 : (Cpi * (2 * zhi) / Real.log zhi) * (1 / zhi) = Cpi * 2 / Real.log zhi := by field_simp [hzhi_pos.ne', (Real.log_pos (by linarith : (1:ℝ) < zhi)).ne']); rw [h3] at h2; (have h4 : Cpi * 2 / Real.log zhi = Cpi * (135/8) / Real.log Y := by rw [hlogzhi_eq]; field_simp [hlogY_pos.ne']; ring); rw [h4] at h2; exact h1.trans h2
      have hrealsum : (∑ l ∈ Phigh2, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) ≤ (28 * C1 * Y / Real.log zlo) * (Cpi * (135/8) / Real.log Y) := by
        (have h1 : (∑ l ∈ Phigh2, ∑ a ∈ S0B, if l ∣ a then vC (a / l) else 0) ≤ ∑ l ∈ Phigh2, (28 * C1 * (Y / (l:ℝ)) / Real.log zlo) := by apply Finset.sum_le_sum; intro l hl; exact hinner_bound l (mem_filter.mp hl).1 (hmemPhigh2lt l hl)); rw [hsum_scaled] at h1
        have hnonneg : 0 ≤ 28 * C1 * Y / Real.log zlo := by
          apply div_nonneg
          · exact mul_nonneg (mul_nonneg (by norm_num) hC1.le) hYpos.le
          · exact (Real.log_pos (by linarith : (1:ℝ) < zlo)).le
        exact h1.trans (mul_le_mul_of_nonneg_left hsum_l hnonneg)
      (have hLhigh_abs : |∑ a ∈ S0B, Lhigh a| = ∑ a ∈ S0B, Lhigh a := by rw [abs_of_nonneg]; apply Finset.sum_nonneg; intro a ha; dsimp only [Lhigh]; apply Finset.sum_nonneg; intro l hl; exact (hvC (a / l)).1); (have hLhigh_le : (∑ a ∈ S0B, Lhigh a) ≤ Chigh * Y / (Real.log Y)^2 := by rw [hLhigh_eq, hsplit_l]; rw [hlogzlo_eq] at hrealsum; refine hrealsum.trans ?_; (have hEqH : (28 * C1 * Y / (delta ε * Real.log Y)) * (Cpi * (135/8) / Real.log Y) = (28 * C1 * Y * (Cpi * (135/8)) / (delta ε)) / (Real.log Y)^2 := by field_simp [hδpos.ne', hlogY_pos.ne']); (have h2 : (28 * C1 * Y * (Cpi * (135/8)) / (delta ε)) / (Real.log Y)^2 = Chigh * Y / (Real.log Y)^2 := by rw [hChigh_def]; field_simp [hδpos.ne']); exact le_of_eq (hEqH.trans h2)); (have hfinalHigh : |∑ a ∈ S0B, Lhigh a| ≤ 0.000000005 * Y / Real.log Y := by rw [hLhigh_abs]; refine hLhigh_le.trans ?_; (have h1 : Chigh * Y / (Real.log Y)^2 = (Chigh / Real.log Y) * (Y / Real.log Y) := by field_simp [hlogY_pos.ne']); rw [h1]; (have hrat : Chigh / Real.log Y ≤ (5/1000000000 : ℝ) := by (have h := hHighTol); simp only [pow_one] at h; (have hle : Chigh / Real.log Y ≤ 2 * Chigh / Real.log N := by (have h1 : Chigh / Real.log Y = Chigh * (Real.log Y)⁻¹ := by rw [div_eq_mul_inv]); (have h2 : Chigh * (Real.log Y)⁻¹ ≤ Chigh * (2 / Real.log N) := by apply mul_le_mul_of_nonneg_left _ hChigh_pos.le; (have hposhalf : (0:ℝ) < Real.log N / 2 := by linarith); (have hone := one_div_le_one_div_of_le hposhalf hlogY_ge_half); (have heq : 1 / (Real.log N / 2) = 2 / Real.log N := by field_simp [hlogNpos.ne']); rw [heq] at hone; (have hleft : (Real.log Y)⁻¹ = 1 / Real.log Y := by rw [one_div]); rw [hleft]; exact hone); (have h3 : 2 * Chigh / Real.log N = Chigh * (2 / Real.log N) := by ring); linarith); exact le_trans hle h); (have hYlog_nonneg : 0 ≤ Y / Real.log Y := div_nonneg hYpos.le hlogY_pos.le); (have := mul_le_mul_of_nonneg_right hrat hYlog_nonneg); (have hnum : (5/1000000000 : ℝ) = 0.000000005 := by norm_num); rw [hnum] at this; simpa [mul_div_assoc] using this); exact hfinalHigh
    exact ⟨hLowB, hHighB⟩
  exact Filter.eventually_atTop.mp hEv
private lemma lowA_algebra_k7q2 (C2 Cpi zlo U ratio Y d L : ℝ)
    (hd : d ≠ 0) (hL : L ≠ 0) (hY : zlo * U = Y) :
    (Cpi * zlo / (d * L)) * (28 * C2 * (2 * U) * ratio / (d * L)^2) =
      (56 * C2 * Cpi / d^3) * ratio * Y / L^3 := by
  rw [← hY]; field_simp [hd, hL]; ring
private theorem low_A_bound_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) :
    ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
      let Y : ℝ := localization N ε
      let zlo : ℝ := Y ^ delta ε
      let zhi : ℝ := Y ^ (16 / 135 : ℝ)
      let L0 : ℝ := Y ^ (119 / 135 : ℝ)
      let U : ℝ := Y ^ (1 - delta ε)
      let gM : ℕ → ℕ := fun m =>
        ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
      let Sset : ℕ → Finset ℕ := fun m =>
        m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
      let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
      let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
      let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
      let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
      let Llow : ℕ → ℝ := fun a =>
        ∑ l ∈ a.primeFactors.filter (fun l : ℕ => (l:ℝ) < zlo), vC (a / l)
      |∑ a ∈ sourceSet false N Y n 1, Llow a| ≤ 0.000000005 * scale N Y n := by
  obtain ⟨C2,X2,hC2,hX2,hbs2⟩ := rough_sieve2_k7q2; (have hεsmall : ε ≤ 1/1000 := by (have hc : (16/135:ℝ)^3/8 ≤ 1/1000 := by norm_num); linarith); obtain ⟨T0,hT0⟩ := window_threshold_k7q2 ε hε hεsmall
  have hW : ∀ᶠ N : ℝ in Filter.atTop, (2 ≤ N ∧ 2 * localization N ε + windowLength N ε ≤ N ∧
      1 < localization N ε ∧ 16 ≤ Real.log N ∧ windowLength N ε ≤ localization N ε) :=
    Filter.eventually_atTop.mpr ⟨T0, hT0⟩
  (have hLogHuge : ∀ᶠ N : ℝ in Filter.atTop, (10:ℝ)^6 ≤ Real.log N := by rw [Filter.eventually_atTop]; refine ⟨Real.exp ((10:ℝ)^6), fun N hN => ?_⟩; (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h); (have hcYpos : 0 < 7/12 + ε := by linarith); (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hδcut8 := delta_le_eight_135_k7q2 ε hε hε0); (have hPowZlo : ∀ᶠ N : ℝ in Filter.atTop, (100:ℝ) * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * delta ε) := eventually_pow_le_k7q2 0 ((7/12+ε)*delta ε) 100 1 (by norm_num) (by norm_num) (by nlinarith))
  have hPow2Zlo : ∀ᶠ N : ℝ in Filter.atTop,
      (2:ℝ) * N^((7/12+ε) * delta ε) ≤ 1 * N^(1:ℝ) :=
    eventually_pow_le_k7q2 ((7/12+ε)*delta ε) 1 2 1 (by norm_num) (by norm_num) (by nlinarith)
  have hPowX2U : ∀ᶠ N : ℝ in Filter.atTop,
      X2 * N^(0:ℝ) ≤ 1 * N^((7/12+ε) * (1 - delta ε)) :=
    eventually_pow_le_k7q2 0 ((7/12+ε)*(1 - delta ε)) X2 1 (by linarith) (by norm_num)
      (by nlinarith [hε, hδcut8])
  set Cpi : ℝ := 2 * Real.log 4 + 4 with hCpi_def
  have hCpi_pos : 0 < Cpi := by rw [hCpi_def]; (have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)); linarith
  set ClowA : ℝ := 56 * C2 * Cpi / (delta ε)^3 with hClowA_def
  have hClowA_pos : 0 < ClowA := by
    rw [hClowA_def]; apply div_pos
    · exact mul_pos (mul_pos (by norm_num) hC2) hCpi_pos
    · exact pow_pos hδpos 3
  have hLowTol : ∀ᶠ N : ℝ in Filter.atTop, 8 * ClowA / (Real.log N)^1 ≤ (2/1000000000 : ℝ) := by (have h := eventually_div_log_pow_le_k7q2 1 (by norm_num) (8 * ClowA) (2/1000000000) (by positivity) (by norm_num)); simpa using h
  have hEv : ∀ᶠ N : ℝ in Filter.atTop, ∀ n ∈ window N ε, let Y : ℝ := localization N ε; let zlo : ℝ := Y ^ delta ε; let zhi : ℝ := Y ^ (16 / 135 : ℝ); let L0 : ℝ := Y ^ (119 / 135 : ℝ); let U : ℝ := Y ^ (1 - delta ε); let gM : ℕ → ℕ := fun m => ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card; let Sset : ℕ → Finset ℕ := fun m => m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi); let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ); let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U; let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1); let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0; let Llow : ℕ → ℝ := fun a => ∑ l ∈ a.primeFactors.filter (fun l : ℕ => (l:ℝ) < zlo), vC (a / l); |∑ a ∈ sourceSet false N Y n 1, Llow a| ≤ 0.000000005 * scale N Y n := by
    filter_upwards [hW, hLogHuge, hPowZlo, hPow2Zlo, hPowX2U, hLowTol] with N hW hLogHuge hPowZlo hPow2Zlo hPowX2U hLowTol; intro n hn; intro Y zlo zhi L0 U gM Sset RP InI theta vC Llow; rcases hW with ⟨hN2, hsmallN, hY1raw, hlog16, hAYraw⟩; (have hYdef : Y = localization N ε := rfl); (have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hN2); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < Y := by simpa [hYdef] using hY1raw); (have hAY : windowLength N ε ≤ Y := by simpa [hYdef] using hAYraw); (have hsmallN' : 2 * Y + windowLength N ε ≤ N := by have h := hsmallN; rw [← hYdef] at h; exact h); (have hApos : 0 < windowLength N ε := by unfold windowLength; exact Real.rpow_pos_of_pos hNpos _); (have h2YltN : 2 * Y < N := by linarith); (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hYlarge : (2:ℝ)^15 < Y := by (have hExpN : N ^ (1/4:ℝ) = Real.exp ((Real.log N)/4) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf); (have hY_ge : N ^ (1/4:ℝ) ≤ Y := by rw [hYdef]; unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hExp : Real.exp 250000 ≤ N ^ (1/4:ℝ) := by rw [hExpN]; apply Real.exp_le_exp.mpr; linarith); (have hbig : (2:ℝ)^15 < Real.exp 250000 := by (have := Real.add_one_le_exp 250000); (have hnum : (2:ℝ)^15 < 250001 := by norm_num); linarith); linarith); (have hzlo_ge100 : 100 ≤ zlo := by (have h := hPowZlo); simp only [Real.rpow_zero, mul_one] at h; (have hEq : N ^ ((7/12+ε)*delta ε) = zlo := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rw [hEq] at h; simpa using h); (have hzlo_pos : 0 < zlo := by linarith); (have hzlo_gt2 : 2 < zlo := by (have : (2:ℝ) ≤ zlo := le_trans (by norm_num : (2:ℝ) ≤ 100) hzlo_ge100); linarith); (have hzhi_pos : 0 < zhi := by dsimp only [zhi]; exact Real.rpow_pos_of_pos hYpos _); (have hL0gt1 : 1 < L0 := by dsimp only [L0]; exact Real.one_lt_rpow hY1 (by norm_num)); (have hL0pos : 0 < L0 := lt_trans zero_lt_one hL0gt1); (have hUpos : 0 < U := by dsimp only [U]; exact Real.rpow_pos_of_pos hYpos _); (have hU2 : U ≤ 2 * U := by (have h := le_add_of_nonneg_left hUpos.le (a := U) (b := U)); simpa [two_mul] using h); (have hzlo_mul_U : zlo * U = Y := by dsimp only [zlo, U]; rw [← Real.rpow_add hYpos]; norm_num); (have hlogY_pos : 0 < Real.log Y := Real.log_pos hY1); (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogzlo_eq : Real.log zlo = delta ε * Real.log Y := by dsimp only [zlo]; rw [Real.log_rpow hYpos]); (have hlogY_le : Real.log Y ≤ Real.log N := by rw [hYdef]; unfold localization; rw [Real.log_rpow hNpos]; (have he : 7/12 + ε ≤ 1 := by linarith); nlinarith [Real.log_pos hN1]); (have hlogY_ge_half : Real.log N / 2 ≤ Real.log Y := by (have hcoef : (1/2 : ℝ) ≤ 7/12 + ε := by (have h1 : (1/2 : ℝ) ≤ 7/12 := by norm_num); exact le_trans h1 (le_add_of_nonneg_right hε.le)); (have hlog_eq : Real.log Y = (7/12 + ε) * Real.log N := by rw [hYdef]; unfold localization; rw [Real.log_rpow hNpos]); rw [hlog_eq]; (have := mul_le_mul_of_nonneg_right hcoef hlogNpos.le); (have heq : ((1/2:ℝ) * Real.log N) = Real.log N / 2 := by ring); linarith); (have hzlo_Npow : zlo = N ^ ((7/12+ε) * delta ε) := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hY_Npow : Y = N ^ (7/12+ε) := by rw [hYdef]; unfold localization; rfl); (have h2zlo_le_N : 2 * zlo ≤ N := by (have h := hPow2Zlo); simp only [Real.rpow_one, mul_one] at h; (have hEq : N ^ ((7/12+ε)*delta ε) = zlo := hzlo_Npow.symm); rw [hEq] at h; simpa using h); (have hzlo_le_Y : zlo ≤ Y := by dsimp only [zlo]; simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hY1.le (show delta ε ≤ 1 by linarith [hδcut8]))); (have hY_lt_NY : Y < N - Y := by linarith [h2YltN]); (have hNY_ge_zlo : zlo ≤ N - Y := le_trans hzlo_le_Y hY_lt_NY.le); (have hU_eq : U = N ^ ((7/12+ε)*(1-delta ε)) := by dsimp only [U]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); (have hX2_le_X : X2 ≤ 2 * U := by (have h := hPowX2U); simp only [Real.rpow_zero, mul_one, one_mul] at h; rw [← hU_eq] at h; exact le_trans h hU2); (have hvC : ∀ m, 0 ≤ vC m ∧ vC m ≤ 28 := by intro m; (have h := vC_bounds_k7q2 ε Y hε hY1 hYlarge m); simpa only [Sset, RP, InI, theta, vC, gM, zlo, zhi, L0, U] using h); (have hzlo_pow8 : zlo ^ 8 ≤ U := by (have hpow : zlo ^ 8 = Y ^ (8 * delta ε) := by dsimp only [zlo]; rw [← Real.rpow_natCast (Y ^ delta ε) 8, ← Real.rpow_mul hYpos.le]; congr 1; ring); rw [hpow]; dsimp only [U]; apply Real.rpow_le_rpow_of_exponent_le hY1.le; nlinarith [hδcut8]); (have hzlo_le_X8 : zlo ≤ (2 * U) ^ (1/8 : ℝ) := by (have hzloeq : (zlo ^ 8) ^ (1/8 : ℝ) = zlo := by rw [← Real.rpow_natCast zlo 8, ← Real.rpow_mul hzlo_pos.le]; norm_num); (have hle : zlo ^ 8 ≤ 2 * U := le_trans hzlo_pow8 hU2); (have h := Real.rpow_le_rpow (pow_nonneg hzlo_pos.le 8) hle (by norm_num : (0:ℝ) ≤ 1/8)); rwa [hzloeq] at h); unfold window at hn; obtain ⟨hnIoc, hnEven⟩ := mem_filter.mp hn; obtain ⟨hfloorN_lt, hn_le_floor⟩ := mem_Ioc.mp hnIoc; (have hn_le : (n:ℝ) ≤ N + windowLength N ε := by (have h1 : (n:ℝ) ≤ (⌊N + windowLength N ε⌋₊ : ℝ) := by exact_mod_cast hn_le_floor); (have h2 : (⌊N + windowLength N ε⌋₊ : ℝ) ≤ N + windowLength N ε := Nat.floor_le (by linarith)); linarith); (have hN_lt_n : N < (n:ℝ) := by (have h1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N); (have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ (n:ℝ) := by (have : ⌊N⌋₊ + 1 ≤ n := by omega); exact_mod_cast this); linarith); (have hS0A_lt_AY : ∀ a ∈ sourceSet false N Y n 1, (a:ℝ) < windowLength N ε + Y := by intro a ha; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; (have hna_eq : ((n - a : ℕ) : ℝ) = (n:ℝ) - (a:ℝ) := Nat.cast_sub hle_n); (have h1 : N - Y < (n:ℝ) - (a:ℝ) := by have := hlow; rwa [hna_eq] at this); linarith); (have hS0A_le2Y : ∀ a ∈ sourceSet false N Y n 1, (a:ℝ) ≤ 2 * Y := by intro a ha; have := hS0A_lt_AY a ha; linarith); (have hS0A_pos : ∀ a ∈ sourceSet false N Y n 1, 0 < a := by intro a ha; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; omega); (have hS0A_le_n : ∀ a ∈ sourceSet false N Y n 1, a ≤ n := by intro a ha; (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; exact hle_n); (let S0A : Finset ℕ := sourceSet false N Y n 1); (let Plo : Finset ℕ := (range (n + 1)).filter (fun l : ℕ => l.Prime ∧ (l:ℝ) < zlo)); (have hmemPlo : ∀ l ∈ Plo, l.Prime ∧ (l:ℝ) < zlo := by intro l hl; simp only [Plo, mem_filter, mem_range] at hl; exact ⟨hl.2.1, hl.2.2⟩); (have hswap := sum_primeFactors_swap_k7q2 S0A vC n (fun l : ℕ => (l:ℝ) < zlo) hS0A_pos hS0A_le_n); (have hLlow_eq : (∑ a ∈ S0A, Llow a) = ∑ l ∈ Plo, ∑ a ∈ S0A, if l ∣ a then vC (a / l) else 0 := by dsimp only [S0A, Plo, Llow]; exact hswap)
    have hinner_bound : ∀ l ∈ Plo, (∑ a ∈ S0A, if l ∣ a then vC (a / l) else 0) ≤ 28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2 := by
      intro l hl; (have hlp : l.Prime := (hmemPlo l hl).1); (have hltzlo : (l:ℝ) < zlo := (hmemPlo l hl).2); (have hlpos : 0 < l := hlp.pos); (have hlRpos : 0 < (l:ℝ) := by exact_mod_cast hlpos); (let X : ℝ := 2 * U); (let R : Finset ℕ := (Icc 1 ⌊X⌋₊).filter (fun k : ℕ => RP k ∧ RP (n - l * k)))
      have hmap : ∀ a ∈ S0A, l ∣ a → vC (a / l) ≠ 0 → a / l ∈ R := by
        intro a ha hdvd hvne; (have hcond : RP (a / l) ∧ InI (a / l) := by dsimp only [vC] at hvne; by_contra hnot; rw [if_neg hnot] at hvne; exact hvne rfl); (have hspec := (sourceSet_false_mem_k7q2 N Y n 1 a).mp ha); rcases hspec with ⟨_, hge1, hle_n, hnaP, hlow, hhigh⟩; (have hcast : ((a / l : ℕ) : ℝ) = (a:ℝ)/(l:ℝ) := Nat.cast_div hdvd (by (have hlnz : l ≠ 0 := hlp.ne_zero); exact_mod_cast hlnz)); (have hmul : a / l * l = a := Nat.div_mul_cancel hdvd); (have hm_ge1 : 1 ≤ a / l := by (have hgt : (1:ℝ) < ((a / l : ℕ) : ℝ) := lt_trans hL0gt1 hcond.2.1); exact_mod_cast hgt.le); (have hm_leX : ((a / l : ℕ) : ℝ) ≤ X := by dsimp only [X]; linarith [hcond.2.2]); (have hmR : RP (a / l) := hcond.1)
        have hna_rough : RP (n - l * (a / l)) := by
          intro p hp hpdvd; (have hrew : n - l * (a / l) = n - a := by rw [Nat.mul_comm l (a / l), hmul]); rw [hrew] at hpdvd
          have hpeq : p = n - a := by
            rcases (Nat.dvd_prime hnaP).mp hpdvd with h | h
            · exact absurd h hp.ne_one
            · exact h
          rw [hpeq]; exact le_trans hNY_ge_zlo (le_of_lt hlow)
        dsimp only [R]; rw [mem_filter, mem_Icc]; exact ⟨⟨hm_ge1, Nat.le_floor hm_leX⟩, hmR, hna_rough⟩
      (have hdiv_bound := sum_div_le_card_k7q2 S0A R vC l hlpos hvC hmap); (have hnpos : 0 < n := by (have h1 : (0:ℝ) < (n:ℝ) := lt_trans hNpos hN_lt_n); (have hnz : n ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1); exact Nat.pos_of_ne_zero hnz); (have hrpos : 0 ≤ (n:ℝ)/(Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact (Nat.cast_pos.mpr (Nat.totient_pos.mpr hnpos)).le); by_cases hex : ∃ a ∈ S0A, l ∣ a
      · obtain ⟨a0, ha0S, hdiv0⟩ := hex
        (have hspec0 := (sourceSet_false_mem_k7q2 N Y n 1 a0).mp ha0S); rcases hspec0 with ⟨_, hge10, hle_n0, hnaP0, hlow0, hhigh0⟩
        have hcop : l.Coprime n := by
          rw [Nat.Prime.coprime_iff_not_dvd hlp]; intro hln; (have hldvd_na : l ∣ n - a0 := Nat.dvd_sub hln hdiv0); rcases (Nat.dvd_prime hnaP0).mp hldvd_na with h | h
          · exact hlp.ne_one h
          · have hlt : (l:ℝ) < ((n - a0 : ℕ) : ℝ) := by exact lt_of_le_of_lt (le_trans (le_of_lt hltzlo) hNY_ge_zlo) hlow0
            (have hEqR : (l:ℝ) = ((n - a0 : ℕ) : ℝ) := by exact_mod_cast h); exact (ne_of_lt hlt) hEqR
        (have hlX_lt_n : (l:ℝ) * X < (n:ℝ) := by (have hXpos : 0 < X := by dsimp only [X]; exact mul_pos (by norm_num) hUpos); (have h1 : (l:ℝ) * X < zlo * X := mul_lt_mul_of_pos_right hltzlo hXpos); (have h2 : zlo * X = 2 * Y := by rw [← hzlo_mul_U]; dsimp only [X]; ring); rw [h2] at h1; linarith [h2YltN, hN_lt_n]); (have hbs := hbs2 X zlo l n hX2_le_X hzlo_gt2 hzlo_le_X8 hlp hlX_lt_n hcop hnEven); dsimp only [X] at hbs ⊢
        calc (∑ a ∈ S0A, if l ∣ a then vC (a / l) else 0)
            ≤ 28 * (R.card : ℝ) := hdiv_bound
          _ ≤ 28 * (C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2) :=
              mul_le_mul_of_nonneg_left hbs (by norm_num)
          _ = 28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2 := by ring
      · have hzero_sum : (∑ a ∈ S0A, if l ∣ a then vC (a / l) else 0) = 0 := by apply Finset.sum_eq_zero; intro a ha; (have hnot : ¬ l ∣ a := fun h => hex ⟨a, ha, h⟩); rw [if_neg hnot]
        rw [hzero_sum]; apply div_nonneg
        · apply mul_nonneg
          · apply mul_nonneg (mul_nonneg (by norm_num) hC2.le); exact mul_nonneg (by norm_num) hUpos.le
          · exact hrpos
        · exact sq_nonneg _
    have hsum_bound : (∑ l ∈ Plo, ∑ a ∈ S0A, if l ∣ a then vC (a / l) else 0) ≤ (Plo.card : ℝ) * (28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2) := by
      calc (∑ l ∈ Plo, ∑ a ∈ S0A, (if l ∣ a then vC (a / l) else (0:ℝ)))
          ≤ ∑ _l ∈ Plo, (28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2) :=
            Finset.sum_le_sum hinner_bound
        _ = (Plo.card : ℝ) * (28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    (have hPlo_card : (Plo.card : ℝ) ≤ Cpi * zlo / Real.log zlo := by (have hb : (1:ℝ) < zlo := by linarith); (have h := prime_interval_card_upper_k7q2 Plo zlo hb (by intro l hl; exact ⟨(hmemPlo l hl).1, le_of_lt (hmemPlo l hl).2⟩)); simpa [hCpi_def] using h); (have hLlow_abs : |∑ a ∈ S0A, Llow a| = ∑ a ∈ S0A, Llow a := by rw [abs_of_nonneg]; apply Finset.sum_nonneg; intro a ha; dsimp only [Llow]; apply Finset.sum_nonneg; intro l hl; exact (hvC (a / l)).1); (have hnpos : 0 < n := by (have h1 : (0:ℝ) < (n:ℝ) := lt_trans hNpos hN_lt_n); (have hnz : n ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1); exact Nat.pos_of_ne_zero hnz); (have hratio_nonneg : 0 ≤ (n:ℝ)/(Nat.totient n : ℝ) := by apply div_nonneg (Nat.cast_nonneg _); exact (Nat.cast_pos.mpr (Nat.totient_pos.mpr hnpos)).le)
    have hLlow_le : (∑ a ∈ S0A, Llow a) ≤ ClowA * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by
      rw [hLlow_eq]; refine hsum_bound.trans ?_
      have hB_nonneg : 0 ≤ 28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2 := by
        have hnum : 0 ≤ 28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) := by
          apply mul_nonneg
          · exact mul_nonneg (mul_nonneg (by norm_num) hC2.le) (mul_nonneg (by norm_num) hUpos.le)
          · exact hratio_nonneg
        exact div_nonneg hnum (sq_nonneg _)
      (have hcombined := mul_le_mul_of_nonneg_right hPlo_card hB_nonneg); (have hAlg := lowA_algebra_k7q2 C2 Cpi zlo U ((n:ℝ)/(Nat.totient n : ℝ)) Y (delta ε) (Real.log Y) hδpos.ne' hlogY_pos.ne' hzlo_mul_U); (have hClow_eq : ClowA = 56 * C2 * Cpi / (delta ε)^3 := hClowA_def); (have hExact : (Cpi * zlo / (Real.log zlo)) * (28 * C2 * (2 * U) * ((n:ℝ)/(Nat.totient n : ℝ)) / (Real.log zlo)^2) = ClowA * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 := by rw [hlogzlo_eq, hClow_eq]; exact hAlg); exact hcombined.trans (le_of_eq hExact)
    have hfinal : |∑ a ∈ S0A, Llow a| ≤ 0.000000005 * scale N Y n := by
      rw [hLlow_abs]; refine hLlow_le.trans ?_; (have h1 : ClowA * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log Y)^3 = (ClowA / (Real.log Y)^3) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y) := by ring); rw [h1]; (have hlam_ge : Real.log N / 2 ≤ Real.log Y := hlogY_ge_half); (have h1lam : ClowA / (Real.log Y)^3 ≤ (8 * ClowA) / (Real.log N)^3 := by (have hcube : (Real.log N / 2)^3 ≤ (Real.log Y)^3 := pow_le_pow_left₀ (by linarith [hlogNpos]) hlam_ge 3); (have hposL : 0 < (Real.log N)^3 := pow_pos hlogNpos 3); (have hLe : (Real.log N / 2)^3 = (Real.log N)^3 / 8 := by ring); rw [hLe] at hcube; rw [div_le_div_iff₀ (pow_pos hlogY_pos 3) hposL]; nlinarith [hcube, hClowA_pos])
      have h2 : ClowA / (Real.log Y)^3 ≤ (2/1000000000 : ℝ) / (Real.log N)^2 := by
        (have h := hLowTol); simp only [pow_one] at h; (have hL3 : (Real.log N)^3 = (Real.log N) * (Real.log N)^2 := by ring); (have hdiv : (8 * ClowA) / (Real.log N * (Real.log N)^2) = ((8 * ClowA) / Real.log N) / (Real.log N)^2 := by field_simp [hlogNpos.ne', (sq_pos_of_pos hlogNpos).ne']); rw [hL3, hdiv] at h1lam
        have hstep : ((8 * ClowA) / Real.log N) / (Real.log N)^2 ≤
            (2/1000000000 : ℝ) / (Real.log N)^2 :=
          div_le_div_of_nonneg_right h (sq_nonneg _)
        exact h1lam.trans hstep
      (have hYnonneg : 0 ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * Y := mul_nonneg hratio_nonneg hYpos.le); (have hmul := mul_le_mul_of_nonneg_right h2 hYnonneg); (have hrhs : (2/1000000000 : ℝ) / (Real.log N)^2 * (((n:ℝ)/(Nat.totient n : ℝ)) * Y) = (2/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by ring); rw [hrhs] at hmul; (have hscale_low0 := scale_lower_k7q2 ε N Y n hε (le_trans hεsmall (by norm_num)) hYdef hN2 hn); (have hscale_low' : (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 ≤ scale N Y n := hscale_low0); (have h3 : (2/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) ≤ 0.000000005 * scale N Y n := by (have hposX : 0 ≤ ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 := div_nonneg hYnonneg (sq_nonneg _)); (have hscale_rhs : (1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2 = (1/2 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by ring); (have htarget : 0.000000005 * ((1/2 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2)) = (2.5/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by ring); (have hmul2 := mul_le_mul_of_nonneg_left hscale_low' (by norm_num : (0:ℝ) ≤ 0.000000005)); (have hle1 : (2/1000000000 : ℝ) * (((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) ≤ 0.000000005 * ((1/2 : ℝ) * ((n:ℝ)/(Nat.totient n : ℝ)) * Y / (Real.log N)^2) := by rw [hscale_rhs, htarget]; exact mul_le_mul_of_nonneg_right (by norm_num) hposX); exact hle1.trans hmul2); exact hmul.trans h3
    exact hfinal
  exact Filter.eventually_atTop.mp hEv
private theorem model_true_bound_k7q2 (ε : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) :
    ∃ K₂ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
      let Y : ℝ := localization N ε
      let zlo : ℝ := Y ^ delta ε
      let zhi : ℝ := Y ^ (16 / 135 : ℝ)
      let L0 : ℝ := Y ^ (119 / 135 : ℝ)
      let U : ℝ := Y ^ (1 - delta ε)
      let gM : ℕ → ℕ := fun m =>
        ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
      let Sset : ℕ → Finset ℕ := fun m =>
        m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
      let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
      let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
      let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
      let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
      let Mb : ℕ → ℝ := fun b => min ((2:ℝ) ^ b * L0) U
      let w : ℕ → ℕ → ℝ := fun j m =>
        if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧
            ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b'))
          then min 1 (vC m / 28) else 0
      (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
        weightedCofactors true N Y (Mb (j / 28)) n (w j)) ≤
        K₂ * Y / Real.log Y := by
  obtain ⟨C1, x1, hC1, hx1, hbs1⟩ := rough_sieve1_k7q2; (have hεsmall : ε ≤ 1 / 1000 := by (have hc : (16 / 135 : ℝ) ^ 3 / 8 ≤ 1 / 1000 := by norm_num); linarith); obtain ⟨T0, hT0⟩ := window_threshold_k7q2 ε hε hεsmall
  have hW : ∀ᶠ N : ℝ in Filter.atTop,
      (2 ≤ N ∧ 2 * localization N ε + windowLength N ε ≤ N ∧
        1 < localization N ε ∧ 16 ≤ Real.log N ∧ windowLength N ε ≤ localization N ε) :=
    Filter.eventually_atTop.mpr ⟨T0, hT0⟩
  have hLogHuge : ∀ᶠ N : ℝ in Filter.atTop, (10:ℝ) ^ 6 ≤ Real.log N := by rw [Filter.eventually_atTop]; refine ⟨Real.exp ((10:ℝ) ^ 6), fun N hN => ?_⟩; (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h
  have hPowL0 : ∀ᶠ N : ℝ in Filter.atTop,
      x1 * N ^ (0:ℝ) ≤ 1 * N ^ ((7 / 12 + ε) * (119 / 135)) :=
    eventually_pow_le_k7q2 0 ((7 / 12 + ε) * (119 / 135)) x1 1
      (by linarith) (by norm_num) (mul_pos (by linarith) (by norm_num))
  have hPowZlo : ∀ᶠ N : ℝ in Filter.atTop,
      (100:ℝ) * N ^ (0:ℝ) ≤ 1 * N ^ ((7 / 12 + ε) * delta ε) :=
    eventually_pow_le_k7q2 0 ((7 / 12 + ε) * delta ε) 100 1
      (by norm_num) (by norm_num)
      (mul_pos (by linarith) (by unfold delta; exact Real.rpow_pos_of_pos hε _))
  (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hδcut8 := delta_le_eight_135_k7q2 ε hε hε0); (let Cpi : ℝ := 2 * Real.log 4 + 4); (have hCpi_pos : 0 < Cpi := by dsimp only [Cpi]; (have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)); linarith); (let K2 : ℝ := 20 * Cpi * C1 / (delta ε) ^ 2); refine ⟨K2, ?_⟩
  have hEv : ∀ᶠ N : ℝ in Filter.atTop, ∀ n ∈ window N ε, let Y : ℝ := localization N ε; let zlo : ℝ := Y ^ delta ε; let zhi : ℝ := Y ^ (16 / 135 : ℝ); let L0 : ℝ := Y ^ (119 / 135 : ℝ); let U : ℝ := Y ^ (1 - delta ε); let gM : ℕ → ℕ := fun m => ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card; let Sset : ℕ → Finset ℕ := fun m => m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi); let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ); let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U; let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1); let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0; let Mb : ℕ → ℝ := fun b => min ((2:ℝ) ^ b * L0) U; let w : ℕ → ℕ → ℝ := fun j m => if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧ ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b')) then min 1 (vC m / 28) else 0; (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, weightedCofactors true N Y (Mb (j / 28)) n (w j)) ≤ K2 * Y / Real.log Y := by
    filter_upwards [hW, hLogHuge, hPowL0, hPowZlo] with N hW hLogHuge hPowL0 hPowZlo; intro n hn; intro Y zlo zhi L0 U gM Sset RP InI theta vC Mb w; rcases hW with ⟨hN2, hsmallN, hY1raw, hlog16, hAYraw⟩; (have hYdef : Y = localization N ε := rfl); (have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hN2); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < Y := by simpa [hYdef] using hY1raw); (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogN1 : 1 ≤ Real.log N := by linarith); (have hlogY_pos : 0 < Real.log Y := Real.log_pos hY1); (have hlogY_eq : Real.log Y = (7 / 12 + ε) * Real.log N := by rw [hYdef]; unfold localization; rw [Real.log_rpow hNpos]); (have hlogY_ge_half : Real.log N / 2 ≤ Real.log Y := by rw [hlogY_eq]; (have hcoef : (1 / 2 : ℝ) ≤ 7 / 12 + ε := by (have h1 : (1 / 2 : ℝ) ≤ 7 / 12 := by norm_num); exact le_trans h1 (le_add_of_nonneg_right hε.le)); (have := mul_le_mul_of_nonneg_right hcoef hlogNpos.le); (have heq : ((1 / 2 : ℝ) * Real.log N) = Real.log N / 2 := by ring); linarith); (have hlogN_le_2logY : Real.log N ≤ 2 * Real.log Y := by linarith); (have hlogY_le : Real.log Y ≤ Real.log N := by rw [hlogY_eq]; (have he : 7 / 12 + ε ≤ 1 := by linarith); nlinarith [hlogNpos]); (have hzlo_pos : 0 < zlo := by dsimp only [zlo]; exact Real.rpow_pos_of_pos hYpos _); (have hzlo_ge100 : 100 ≤ zlo := by (have h := hPowZlo); simp only [Real.rpow_zero, mul_one, one_mul] at h; (have hEq : N ^ ((7 / 12 + ε) * delta ε) = zlo := by dsimp only [zlo]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rwa [hEq] at h); (have hzlo_gt2 : 2 < zlo := lt_of_lt_of_le (by norm_num : (2:ℝ) < 100) hzlo_ge100); (have hL0x1 : x1 ≤ L0 := by (have h := hPowL0); simp only [Real.rpow_zero, mul_one, one_mul] at h; (have hEq : N ^ ((7 / 12 + ε) * (119 / 135)) = L0 := by dsimp only [L0]; rw [hYdef, localization, ← Real.rpow_mul hNpos.le]); rwa [hEq] at h); (have hL0pos : 0 < L0 := by dsimp only [L0]; exact Real.rpow_pos_of_pos hYpos _); (have hUpos : 0 < U := by dsimp only [U]; exact Real.rpow_pos_of_pos hYpos _); (have hLU : L0 ≤ U := by dsimp only [L0, U]; apply Real.rpow_le_rpow_of_exponent_le hY1.le; (have hδ16 : delta ε ≤ 16 / 135 := by linarith [hδcut8]); linarith); (have hzlo_mul_U : zlo * U = Y := by dsimp only [zlo, U]; rw [← Real.rpow_add hYpos]; norm_num); (have hlogzlo_eq : Real.log zlo = delta ε * Real.log Y := by dsimp only [zlo]; rw [Real.log_rpow hYpos]); (have hlogzlo_pos : 0 < Real.log zlo := by rw [hlogzlo_eq]; exact mul_pos hδpos hlogY_pos); (have hzlo_pow4 : zlo ^ 4 = Y ^ (4 * delta ε) := by dsimp only [zlo]; rw [← Real.rpow_natCast (Y ^ delta ε) 4, ← Real.rpow_mul hYpos.le]; congr 1; ring); (have hzlo4_le_L0 : zlo ^ 4 ≤ L0 := by rw [hzlo_pow4]; dsimp only [L0]; apply Real.rpow_le_rpow_of_exponent_le hY1.le; nlinarith [hδcut8]); (have hYlarge : (2:ℝ) ^ 15 < Y := by (have hExpN : N ^ (1 / 4 : ℝ) = Real.exp ((Real.log N) / 4) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf); (have hY_ge : N ^ (1 / 4 : ℝ) ≤ Y := by rw [hYdef]; unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hExp : Real.exp 250000 ≤ N ^ (1 / 4 : ℝ) := by rw [hExpN]; apply Real.exp_le_exp.mpr; linarith); (have hbig : (2:ℝ) ^ 15 < Real.exp 250000 := by (have := Real.add_one_le_exp 250000); (have hnum : (2:ℝ) ^ 15 < 250001 := by norm_num); linarith); linarith); (have hvC : ∀ m : ℕ, 0 ≤ vC m ∧ vC m ≤ 28 := by intro m; (have h := vC_bounds_k7q2 ε Y hε hY1 hYlarge m); simpa only [Sset, RP, InI, theta, vC, gM, zlo, zhi, L0, U] using h)
    have hMb_ge_L0 : ∀ b : ℕ, L0 ≤ Mb b := by
      intro b; dsimp only [Mb]; apply le_min
      · (have h1 : (1:ℝ) ≤ (2:ℝ) ^ b := one_le_pow₀ (by norm_num)); (have hm := mul_le_mul_of_nonneg_right h1 hL0pos.le); simpa using hm
      · exact hLU
    have hMb_le_U : ∀ b : ℕ, Mb b ≤ U := fun b => min_le_right _ _
    have hterm : ∀ j : ℕ, weightedCofactors true N Y (Mb (j / 28)) n (w j) ≤ (2 * Cpi * C1 / (delta ε) ^ 2) * Y / (Real.log Y) ^ 2 := by
      intro j
      set x : ℝ := Mb (j / 28) with hxdef
      (have hxgeL0 : L0 ≤ x := hMb_ge_L0 (j / 28)); (have hxleU : x ≤ U := hMb_le_U (j / 28)); (have hxpos : 0 < x := lt_of_lt_of_le hL0pos hxgeL0); (have hx1 : x1 ≤ x := le_trans hL0x1 hxgeL0); (have hz4x : zlo ^ 4 ≤ x := le_trans hzlo4_le_L0 hxgeL0); (have hquart : zlo ≤ x ^ (1 / 4 : ℝ) := by (have hzloeq : (zlo ^ 4) ^ (1 / 4 : ℝ) = zlo := by rw [← Real.rpow_natCast zlo 4, ← Real.rpow_mul hzlo_pos.le]; norm_num); (have h := Real.rpow_le_rpow (pow_nonneg hzlo_pos.le 4) hz4x (by norm_num : (0:ℝ) ≤ 1 / 4)); rwa [hzloeq] at h); (let R : Finset ℕ := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun k : ℕ => RP k)); (have hRcard : (R.card : ℝ) ≤ C1 * x / Real.log zlo := by simpa only [R, RP] using hbs1 x zlo hx1 hzlo_gt2 hquart); (have hterm_le : ∀ m ∈ R, (1:ℝ) / (m:ℝ) ≤ 1 / x := by intro m hm; rw [mem_filter, mem_Ioc] at hm; obtain ⟨⟨hflo, _⟩, _⟩ := hm; (have hmlt_nat : ⌊x⌋₊ + 1 ≤ m := by omega); (have hmltR : ((⌊x⌋₊ : ℝ) + 1) ≤ (m:ℝ) := by exact_mod_cast hmlt_nat); (have hxlt_floor : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x); (have hmlt : x < (m:ℝ) := by linarith); exact one_div_le_one_div_of_le hxpos hmlt.le)
      have hRsum_le : (∑ m ∈ R, (1:ℝ) / (m:ℝ)) ≤ (R.card : ℝ) * (1 / x) := by
        calc ∑ m ∈ R, (1:ℝ) / (m:ℝ) ≤ ∑ _m ∈ R, (1 / x) :=
              Finset.sum_le_sum hterm_le
          _ = (R.card : ℝ) * (1 / x) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hRsum_le2 : (∑ m ∈ R, (1:ℝ) / (m:ℝ)) ≤ C1 / Real.log zlo := by
        refine hRsum_le.trans ?_
        calc (R.card : ℝ) * (1 / x) ≤ (C1 * x / Real.log zlo) * (1 / x) :=
              mul_le_mul_of_nonneg_right hRcard (by positivity)
          _ = C1 / Real.log zlo := by
              field_simp [hxpos.ne', hlogzlo_pos.ne']
      let Fset : Finset ℕ := (range (n + 1)).filter (fun m : ℕ => x < (m:ℝ) ∧ (m:ℝ) ≤ 2 * x)
      set B : ℝ := 2 * Cpi * Y / (delta ε * Real.log Y) with hBdef
      have hB_nonneg : 0 ≤ B := by
        rw [hBdef]; apply div_nonneg
        · exact mul_nonneg (mul_nonneg (by norm_num) hCpi_pos.le) hYpos.le
        · exact (mul_pos hδpos hlogY_pos).le
      have hpoint : ∀ m ∈ Fset, w j m * (cofactorCount true N Y n m : ℝ) ≤ B * (if RP m then (1:ℝ) / (m:ℝ) else 0) := by
        intro m hm; rw [mem_filter] at hm; obtain ⟨_, hxlt, hmle2x⟩ := hm; (have hmpos : 0 < (m:ℝ) := lt_trans hxpos hxlt); (have hmlt2U : (m:ℝ) ≤ 2 * U := le_trans hmle2x (mul_le_mul_of_nonneg_left hxleU (by norm_num : (0:ℝ) ≤ 2)))
        have hw_le1 : w j m ≤ 1 := by
          dsimp only [w]; split_ifs with hblk
          · exact min_le_left _ _
          · norm_num
        have hw_nn : 0 ≤ w j m := by
          dsimp only [w]; split_ifs with hblk
          · exact le_min (by norm_num) (div_nonneg (hvC m).1 (by norm_num))
          · norm_num
        have hcof_nn : (0:ℝ) ≤ (cofactorCount true N Y n m : ℝ) := Nat.cast_nonneg _
        have hred : w j m * (cofactorCount true N Y n m : ℝ) ≤
            1 * (cofactorCount true N Y n m : ℝ) :=
          mul_le_mul_of_nonneg_right hw_le1 hcof_nn
        by_cases hRPm : RP m
        · have hcof_card : (cofactorCount true N Y n m : ℝ) ≤ (Nat.primeCounting ⌊2 * Y / (m:ℝ)⌋₊ : ℝ) := by unfold cofactorCount; simp only [if_true]; (have hsub : (((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ Y < ((m * p : ℕ) : ℝ) ∧ ((m * p : ℕ) : ℝ) ≤ 2 * Y)).card) ≤ (Nat.primesLE ⌊2 * Y / (m:ℝ)⌋₊).card := by apply Finset.card_le_card; intro p hp; rw [mem_filter] at hp; obtain ⟨_, hpP, _, hYle⟩ := hp; (have hcast : ((m * p : ℕ) : ℝ) = (m:ℝ) * (p:ℝ) := by push_cast; ring); rw [hcast] at hYle; (have hple2Y : (p:ℝ) * (m:ℝ) ≤ 2 * Y := by rw [mul_comm]; exact hYle); (have hple : (p:ℝ) ≤ 2 * Y / (m:ℝ) := by rw [le_div_iff₀ hmpos]; exact hple2Y); exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hple, hpP⟩); (have hcard_eq : (Nat.primeCounting ⌊2 * Y / (m:ℝ)⌋₊ : ℝ) = ((Nat.primesLE ⌊2 * Y / (m:ℝ)⌋₊).card : ℝ) := by rw [← Nat.primesLE_card_eq_primeCounting]); rw [hcard_eq]; exact_mod_cast hsub
          have hcof_bound : (cofactorCount true N Y n m : ℝ) ≤ B * (1 / (m:ℝ)) := by
            (have harg_ge : zlo ≤ 2 * Y / (m:ℝ) := by rw [le_div_iff₀ hmpos]; (have h1 : (m:ℝ) * zlo ≤ (2 * U) * zlo := mul_le_mul_of_nonneg_right hmlt2U hzlo_pos.le); (have h2 : (2 * U) * zlo = 2 * Y := by rw [show (2 * U) * zlo = 2 * (zlo * U) by ring, hzlo_mul_U]); rw [h2] at h1; simpa [mul_comm] using h1); (have hxarg_gt1 : 1 < 2 * Y / (m:ℝ) := lt_of_lt_of_le (by norm_num : (1:ℝ) < 100) (le_trans hzlo_ge100 harg_ge)); (have hargpos : 0 < 2 * Y / (m:ℝ) := lt_trans zero_lt_one hxarg_gt1); (have hlogarg_ge : delta ε * Real.log Y ≤ Real.log (2 * Y / (m:ℝ)) := by (have hle := Real.log_le_log hzlo_pos harg_ge); rwa [hlogzlo_eq] at hle); (have hpc := primeCounting_upper_k7q2 (2 * Y / (m:ℝ)) hxarg_gt1)
            have hpc2 : (Nat.primeCounting ⌊2 * Y / (m:ℝ)⌋₊ : ℝ) ≤ Cpi * (2 * Y / (m:ℝ)) / (delta ε * Real.log Y) := by
              refine hpc.trans ?_
              have hnum0 : 0 ≤ (2 * Real.log 4 + 4) * (2 * Y / (m:ℝ)) := by
                apply mul_nonneg
                · (have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)); linarith
                · exact hargpos.le
              (have hdenpos : 0 < delta ε * Real.log Y := mul_pos hδpos hlogY_pos); (have hlogargpos : 0 < Real.log (2 * Y / (m:ℝ)) := Real.log_pos hxarg_gt1); (have h := div_le_div_of_nonneg_left hnum0 hdenpos hlogarg_ge); simpa only [Cpi] using h
            (have hcof2 := hcof_card.trans hpc2); (have hEq : Cpi * (2 * Y / (m:ℝ)) / (delta ε * Real.log Y) = B * (1 / (m:ℝ)) := by rw [hBdef]; field_simp [hmpos.ne', hδpos.ne', hlogY_pos.ne']; try ring); exact hcof2.trans (le_of_eq hEq)
          calc w j m * (cofactorCount true N Y n m : ℝ)
              ≤ 1 * (cofactorCount true N Y n m : ℝ) := hred
            _ = (cofactorCount true N Y n m : ℝ) := one_mul _
            _ ≤ B * (1 / (m:ℝ)) := hcof_bound
            _ = B * (if RP m then (1:ℝ) / (m:ℝ) else 0) := by rw [if_pos hRPm]
        · have hnot : ¬(RP m ∧ InI m) := fun h => hRPm h.1
          have hv0 : vC m = 0 := by dsimp only [vC]; rw [if_neg hnot]
          have hw0 : w j m = 0 := by
            dsimp only [w]; split_ifs with hblk
            · rw [hv0]; norm_num
            · rfl
          rw [hw0, if_neg hRPm]; simp
      have hsubR : Fset.filter RP ⊆ R := by
        intro m hm; rw [mem_filter] at hm; obtain ⟨hmF, hmRP⟩ := hm; rw [mem_filter] at hmF; obtain ⟨_, hxlt, hmle2x⟩ := hmF; dsimp only [R]; rw [mem_filter, mem_Ioc]; refine ⟨⟨?_, ?_⟩, hmRP⟩
        · (have hflo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le); (have hltR : (⌊x⌋₊ : ℝ) < (m:ℝ) := lt_of_le_of_lt hflo hxlt); exact_mod_cast hltR
        · exact Nat.le_floor hmle2x
      have hsum_le : (∑ m ∈ Fset, w j m * (cofactorCount true N Y n m : ℝ)) ≤ B * (C1 / Real.log zlo) := by
        calc (∑ m ∈ Fset, w j m * (cofactorCount true N Y n m : ℝ))
            ≤ ∑ m ∈ Fset, B * (if RP m then (1:ℝ) / (m:ℝ) else 0) :=
              Finset.sum_le_sum hpoint
          _ = B * ∑ m ∈ Fset, (if RP m then (1:ℝ) / (m:ℝ) else 0) := by
              rw [Finset.mul_sum]
          _ = B * ∑ m ∈ Fset.filter RP, (1:ℝ) / (m:ℝ) := by
              congr 1
              exact (Finset.sum_filter (s := Fset) (p := RP)
                (f := fun m : ℕ => (1:ℝ) / (m:ℝ))).symm
          _ ≤ B * ∑ m ∈ R, (1:ℝ) / (m:ℝ) := by
              apply mul_le_mul_of_nonneg_left _ hB_nonneg
              exact Finset.sum_le_sum_of_subset_of_nonneg hsubR
                (fun m hm _ => by positivity)
          _ ≤ B * (C1 / Real.log zlo) :=
              mul_le_mul_of_nonneg_left hRsum_le2 hB_nonneg
      (have hBC : B * (C1 / Real.log zlo) = (2 * Cpi * C1 / (delta ε) ^ 2) * Y / (Real.log Y) ^ 2 := by rw [hBdef, hlogzlo_eq]; field_simp [hδpos.ne', hlogY_pos.ne']; try ring); unfold weightedCofactors; change (∑ m ∈ Fset, w j m * (cofactorCount true N Y n m : ℝ)) ≤ _; exact hsum_le.trans (le_of_eq hBC)
    have hcard_le : ((⌈(4:ℝ) * Real.log N⌉₊ : ℕ) : ℝ) ≤ 10 * Real.log Y := by (have hceil : ((⌈(4:ℝ) * Real.log N⌉₊ : ℕ) : ℝ) < 4 * Real.log N + 1 := Nat.ceil_lt_add_one (by linarith)); (have h1 : 4 * Real.log N + 1 ≤ 5 * Real.log N := by linarith); (have h2 : 5 * Real.log N ≤ 10 * Real.log Y := by (have h := mul_le_mul_of_nonneg_left hlogN_le_2logY (by norm_num : (0:ℝ) ≤ 5)); linarith); linarith
    have hB2_nn : 0 ≤ (2 * Cpi * C1 / (delta ε) ^ 2) * Y / (Real.log Y) ^ 2 := by
      apply div_nonneg
      · apply mul_nonneg
        · apply div_nonneg
          · exact mul_nonneg (mul_nonneg (by norm_num) hCpi_pos.le) hC1.le
          · exact sq_nonneg _
        · exact hYpos.le
      · exact sq_nonneg _
    calc (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
          weightedCofactors true N Y (Mb (j / 28)) n (w j))
        ≤ ∑ _j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
            ((2 * Cpi * C1 / (delta ε) ^ 2) * Y / (Real.log Y) ^ 2) :=
          Finset.sum_le_sum (fun j hj => hterm j)
      _ = ((⌈(4:ℝ) * Real.log N⌉₊ : ℕ) : ℝ) *
            ((2 * Cpi * C1 / (delta ε) ^ 2) * Y / (Real.log Y) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      _ ≤ (10 * Real.log Y) *
            ((2 * Cpi * C1 / (delta ε) ^ 2) * Y / (Real.log Y) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le hB2_nn
      _ = K2 * Y / Real.log Y := by
          dsimp only [K2]
          field_simp [hlogY_pos.ne']
          try ring
  exact Filter.eventually_atTop.mp hEv
private theorem pair_decomp_k7q2 (ε N : ℝ) (hε : 0 < ε)
    (hε0 : ε < (16 / 135 : ℝ) ^ 3 / 8) (hN2 : 2 ≤ N)
    (hlogN : 1000 ≤ Real.log N)
    (hYlarge : (2:ℝ) ^ 15 < localization N ε)
    (h2Y : 2 * localization N ε ≤ N)
    (hAY : windowLength N ε ≤ localization N ε)
    (n : ℕ) (hn : n ∈ window N ε) (model : Bool) (tol : ℝ) :
    let Y : ℝ := localization N ε
    let zlo : ℝ := Y ^ delta ε
    let zhi : ℝ := Y ^ (16 / 135 : ℝ)
    let L0 : ℝ := Y ^ (119 / 135 : ℝ)
    let U : ℝ := Y ^ (1 - delta ε)
    let gM : ℕ → ℕ := fun m =>
      ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
    let Sset : ℕ → Finset ℕ := fun m =>
      m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
    let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ)
    let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U
    let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1)
    let vC : ℕ → ℝ := fun m => if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
    let F : ℕ → ℝ := fun a =>
      if zlo ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < zhi then (gM a : ℝ) else 0
    let LS : ℕ → ℝ := fun a => ∑ l ∈ Sset a, vC (a / l)
    let Llow : ℕ → ℝ := fun a =>
      ∑ l ∈ a.primeFactors.filter (fun l : ℕ => (l:ℝ) < zlo), vC (a / l)
    let Lhigh : ℕ → ℝ := fun a =>
      ∑ l ∈ a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi), vC (a / l)
    let Mb : ℕ → ℝ := fun b => min ((2:ℝ) ^ b * L0) U
    let w : ℕ → ℕ → ℝ := fun j m =>
      if (Mb (j / 28) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb (j / 28) ∧
          ∀ b' < j / 28, ¬(Mb b' < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mb b'))
        then min 1 (vC m / 28) else 0
    pairRemoved model true N Y n zlo zhi =
        ∑ a ∈ sourceSet model N Y n 1, F a →
    |∑ a ∈ sourceSet model N Y n 1, (F a - LS a)| ≤ 0.00000001 * tol →
    |∑ a ∈ sourceSet model N Y n 1, Llow a| ≤ 0.000000005 * tol →
    |∑ a ∈ sourceSet model N Y n 1, Lhigh a| ≤ 0.000000005 * tol →
    |pairRemoved model true N Y n zlo zhi -
      ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
        weightedCofactors model N Y (Mb (j / 28)) n (w j)| ≤
      0.00000002 * tol := by
  intro Y zlo zhi L0 U gM Sset RP InI theta vC F LS Llow Lhigh Mb w; intro hpair hEx hL hH; (have hYdef : Y = localization N ε := rfl); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < Y := by rw [hYdef]; unfold localization; exact Real.one_lt_rpow hN1 (by linarith)); (have hYpos : 0 < Y := lt_trans zero_lt_one hY1); (have hδpos : 0 < delta ε := by unfold delta; exact Real.rpow_pos_of_pos hε _); (have hδcut8 := delta_le_eight_135_k7q2 ε hε hε0); (have hzle : zlo ≤ zhi := by dsimp only [zlo, zhi]; apply Real.rpow_le_rpow_of_exponent_le hY1.le; linarith [hδcut8]); (have hvC : ∀ m : ℕ, 0 ≤ vC m ∧ vC m ≤ 28 := by intro m; (have h := vC_bounds_k7q2 ε Y hε hY1 hYlarge m); simpa only [Sset, RP, InI, theta, vC, gM, zlo, zhi, L0, U] using h); (have hvsupp : ∀ m : ℕ, ¬(L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U) → vC m = 0 := by intro m hm; dsimp only [vC]; rw [if_neg]; intro hcond; exact hm hcond.2); (have hcof := cofactor_rewrite_aux_k7q2 ε N Y L0 U hε hε0 hN2 hlogN hYdef rfl rfl Mb (fun b => rfl) vC (fun m => (hvC m).1) (fun m => (hvC m).2) hvsupp h2Y hAY n hn model); (let S0 : Finset ℕ := sourceSet model N Y n 1)
  have hpart : ∀ a : ℕ, ∑ l ∈ a.primeFactors, vC (a / l) = LS a + Llow a + Lhigh a := by
    intro a; dsimp only [LS, Llow, Lhigh, Sset]; (have h1 := Finset.sum_filter_add_sum_filter_not (s := a.primeFactors) (p := fun l : ℕ => (l:ℝ) < zlo) (f := fun l => vC (a / l))); (have h2 := Finset.sum_filter_add_sum_filter_not (s := a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zlo)) (p := fun l : ℕ => (l:ℝ) < zhi) (f := fun l => vC (a / l)))
    have hf1 : (a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zlo)).filter (fun l : ℕ => (l:ℝ) < zhi) = a.primeFactors.filter (fun l : ℕ => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi) := by
      ext l; simp only [mem_filter]; constructor
      · rintro ⟨⟨hl, hnlo⟩, hhi⟩; exact ⟨hl, le_of_not_gt hnlo, hhi⟩
      · rintro ⟨hl, hlo, hhi⟩; exact ⟨⟨hl, not_lt.mpr hlo⟩, hhi⟩
    have hf2 : (a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zlo)).filter (fun l : ℕ => ¬ (l:ℝ) < zhi) = a.primeFactors.filter (fun l : ℕ => ¬ (l:ℝ) < zhi) := by
      ext l; simp only [mem_filter]; constructor
      · rintro ⟨⟨hl, _⟩, hhi⟩; exact ⟨hl, hhi⟩
      · rintro ⟨hl, hhi⟩; refine ⟨⟨hl, ?_⟩, hhi⟩; intro hlo; exact hhi (lt_of_lt_of_le hlo hzle)
    rw [← h1, ← h2, hf1, hf2]; ring
  (have hWsplit : (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, weightedCofactors model N Y (Mb (j / 28)) n (w j)) = (∑ a ∈ S0, LS a) + (∑ a ∈ S0, Llow a) + (∑ a ∈ S0, Lhigh a) := by rw [hcof]; change (∑ a ∈ S0, ∑ l ∈ a.primeFactors, vC (a / l)) = _; rw [Finset.sum_congr rfl (fun a ha => hpart a)]; simp only [Finset.sum_add_distrib]); (have hEeq : (∑ a ∈ S0, (F a - LS a)) = (∑ a ∈ S0, F a) - (∑ a ∈ S0, LS a) := by simpa using (Finset.sum_sub_distrib (s := S0) (f := F) (g := LS))); (have hdiff : pairRemoved model true N Y n zlo zhi - (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, weightedCofactors model N Y (Mb (j / 28)) n (w j)) = (∑ a ∈ S0, (F a - LS a)) - (∑ a ∈ S0, Llow a) - (∑ a ∈ S0, Lhigh a) := by rw [hpair, hWsplit, hEeq]; ring)
  have htri : |(∑ a ∈ S0, (F a - LS a)) - (∑ a ∈ S0, Llow a) - (∑ a ∈ S0, Lhigh a)| ≤ |∑ a ∈ S0, (F a - LS a)| + |∑ a ∈ S0, Llow a| + |∑ a ∈ S0, Lhigh a| := by
    have h1 : |(∑ a ∈ S0, (F a - LS a)) - (∑ a ∈ S0, Llow a) - (∑ a ∈ S0, Lhigh a)| ≤ |(∑ a ∈ S0, (F a - LS a)) - (∑ a ∈ S0, Llow a)| + |∑ a ∈ S0, Lhigh a| := by
      simpa [sub_eq_add_neg, abs_neg] using
        (abs_add_le ((∑ a ∈ S0, (F a - LS a)) - (∑ a ∈ S0, Llow a))
          (-(∑ a ∈ S0, Lhigh a)))
    (have h2 : |(∑ a ∈ S0, (F a - LS a)) - (∑ a ∈ S0, Llow a)| ≤ |∑ a ∈ S0, (F a - LS a)| + |∑ a ∈ S0, Llow a| := by simpa [sub_eq_add_neg, abs_neg] using (abs_add_le (∑ a ∈ S0, (F a - LS a)) (-(∑ a ∈ S0, Llow a)))); linarith
  calc |pairRemoved model true N Y n zlo zhi -
        (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
          weightedCofactors model N Y (Mb (j / 28)) n (w j))|
      = |(∑ a ∈ S0, (F a - LS a)) - (∑ a ∈ S0, Llow a) - (∑ a ∈ S0, Lhigh a)| := by
          rw [hdiff]
    _ ≤ |∑ a ∈ S0, (F a - LS a)| + |∑ a ∈ S0, Llow a| + |∑ a ∈ S0, Lhigh a| := htri
    _ ≤ 0.00000002 * tol := by linarith [hEx, hL, hH]

/-- LEAF: Jia page 283 display 59, the specialization of the pair removed layers to Lemma 19 cofactor sums, HARD.
Write each removed element as m times its least prime factor, which lies between Y to
delta and Y to 16/135, so m lies in the Lemma 19 range. On dyadic blocks of m the weight is
a bounded rough indicator of m alone; boundary terms cost 0.00000004 times the scale.
The summed model cofactor counts are at most K₂ Y over log Y. -/
theorem pair_rough_transfer_reduction :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (K K₂ : ℝ) (M : ℕ → ℝ → ℝ) (w : ℕ → ℝ → ℕ → ℝ),
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (119 / 135 : ℝ) ≤ M j N ∧
          M j N ≤ (localization N ε) ^ (1 - delta ε)) ∧
      (∀ j : ℕ, ∀ N : ℝ, ∀ m : ℕ, 0 ≤ w j N m ∧ w j N m ≤ 1) ∧
      (∀ j : ℕ, ∀ N : ℝ, 2 ≤ N → ∀ m p : ℕ, p.Prime → p ∣ m →
        (p : ℝ) < (localization N ε) ^ delta ε → w j N m = 0) ∧
      ∃ T : ℝ, ∀ N : ℝ, T ≤ N → ∀ n ∈ window N ε,
        ∑ j ∈ range ⌈K * log N⌉₊,
          weightedCofactors true N (localization N ε) (M j N) n (w j N) ≤
          K₂ * localization N ε / log (localization N ε) ∧
        |pairRemoved false true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ)) -
            singular n / log N * pairRemoved true true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ))| ≤
          0.00000004 * scale N (localization N ε) n +
          ∑ j ∈ range ⌈K * log N⌉₊,
            |weightedCofactors false N (localization N ε) (M j N) n (w j N) -
              singular n / log N *
                weightedCofactors true N (localization N ε) (M j N) n (w j N)| := by
  refine ⟨(16 / 135 : ℝ) ^ 3 / 8, by norm_num, ?_⟩; intro ε hε hε0; (have hεsmall : ε ≤ 1 / 1000 := by (have hc : (16 / 135 : ℝ) ^ 3 / 8 ≤ 1 / 1000 := by norm_num); linarith); obtain ⟨K2, Tmb, hmb⟩ := model_true_bound_k7q2 ε hε hε0; obtain ⟨Tlayer, hlayer⟩ := layer_rewrite_k7q2 ε hε hε0; obtain ⟨Tw, hTw⟩ := window_threshold_k7q2 ε hε hεsmall; obtain ⟨TexA, hExA⟩ := excess_A_bound_k7q2 ε hε hε0; obtain ⟨ThiA, hHiA⟩ := high_A_bound_k7q2 ε hε hε0; obtain ⟨TexB, hExB⟩ := excess_B_bound_k7q2 ε hε hε0; obtain ⟨TloB, hLoB⟩ := low_high_B_bounds_k7q2 ε hε hε0; obtain ⟨TloA, hLoA⟩ := low_A_bound_k7q2 ε hε hε0
  let Mbfun : ℕ → ℝ → ℝ := fun b N =>
    min ((2:ℝ) ^ b * (localization N ε) ^ (119 / 135 : ℝ))
      ((localization N ε) ^ (1 - delta ε))
  let Mfun : ℕ → ℝ → ℝ := fun j N => Mbfun (j / 28) N
  let vCfun : ℝ → ℕ → ℝ := fun N m =>
    let Y : ℝ := localization N ε; let zlo : ℝ := Y ^ delta ε; let zhi : ℝ := Y ^ (16 / 135 : ℝ); let L0 : ℝ := Y ^ (119 / 135 : ℝ); let U : ℝ := Y ^ (1 - delta ε)
    let gM : ℕ → ℕ := fun m =>
      ((pairDomain true Y ⌊Real.sqrt (2 * Y)⌋₊).filter (fun pq => pq.1 * pq.2 ∣ m)).card
    let Sset : ℕ → Finset ℕ := fun m =>
      m.primeFactors.filter (fun l => zlo ≤ (l:ℝ) ∧ (l:ℝ) < zhi)
    let RP : ℕ → Prop := fun m => ∀ p : ℕ, p.Prime → p ∣ m → zlo ≤ (p:ℝ); let InI : ℕ → Prop := fun m => L0 < (m:ℝ) ∧ (m:ℝ) ≤ 2 * U; let theta : ℕ → ℝ := fun m => 1 / (((Sset m).card : ℝ) + 1); if RP m ∧ InI m then (gM m : ℝ) * theta m else 0
  let wfun : ℕ → ℝ → ℕ → ℝ := fun j N m =>
    if (Mbfun (j / 28) N < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mbfun (j / 28) N ∧
        ∀ b' < j / 28, ¬(Mbfun b' N < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mbfun b' N))
      then min 1 (vCfun N m / 28) else 0
  refine ⟨4, K2, Mfun, wfun, ?_, ?_, ?_, ?_⟩
  · intro j N hN2; dsimp only [Mfun, Mbfun]; (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hY1 : 1 < localization N ε := by unfold localization; exact Real.one_lt_rpow hN1 (by linarith)); (have hYpos : 0 < localization N ε := lt_trans zero_lt_one hY1); (have hpowpos : 0 < (localization N ε) ^ (119 / 135 : ℝ) := Real.rpow_pos_of_pos hYpos _); (have hpow1 : (1:ℝ) ≤ (2:ℝ) ^ (j / 28) := one_le_pow₀ (by norm_num)); (have h1 : (localization N ε) ^ (119 / 135 : ℝ) ≤ (2:ℝ) ^ (j / 28) * (localization N ε) ^ (119 / 135 : ℝ) := by (have := mul_le_mul_of_nonneg_right hpow1 hpowpos.le); simpa using this); (have h2 : (localization N ε) ^ (119 / 135 : ℝ) ≤ (localization N ε) ^ (1 - delta ε) := by apply Real.rpow_le_rpow_of_exponent_le hY1.le; (have hdcut : delta ε ≤ 16 / 135 := by (have := delta_le_eight_135_k7q2 ε hε hε0); linarith); linarith); exact ⟨le_min h1 h2, min_le_right _ _⟩
  · intro j N m
    dsimp only [wfun]; by_cases hblk : (Mbfun (j / 28) N < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mbfun (j / 28) N ∧ ∀ b' < j / 28, ¬(Mbfun b' N < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mbfun b' N))
    · rw [if_pos hblk]
      constructor
      · apply le_min
        · norm_num
        · apply div_nonneg
          · dsimp only [vCfun]
            split_ifs with hvc
            · apply mul_nonneg
              · exact Nat.cast_nonneg _
              · apply one_div_nonneg.mpr
                have hcard : (0:ℝ) ≤
                    ((((m.primeFactors.filter (fun l : ℕ =>
                      (localization N ε) ^ delta ε ≤ (l:ℝ) ∧
                        (l:ℝ) < (localization N ε) ^ (16 / 135 : ℝ))).card : ℕ)) : ℝ) :=
                  Nat.cast_nonneg _
                linarith
            · norm_num
          · norm_num
      · exact min_le_left _ _
    · rw [if_neg hblk]; constructor <;> norm_num
  · intro j N hN2 m p hp hpm hplt
    dsimp only [wfun]; by_cases hblk : (Mbfun (j / 28) N < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mbfun (j / 28) N ∧ ∀ b' < j / 28, ¬(Mbfun b' N < (m:ℝ) ∧ (m:ℝ) ≤ 2 * Mbfun b' N))
    · rw [if_pos hblk]; (have hnotRP : ¬ (∀ q : ℕ, q.Prime → q ∣ m → (localization N ε) ^ delta ε ≤ (q:ℝ)) := by intro hRP; exact (not_le.mpr hplt) (hRP p hp hpm)); dsimp only [vCfun]; (have hnot : ¬ ((∀ q : ℕ, q.Prime → q ∣ m → (localization N ε) ^ delta ε ≤ (q:ℝ)) ∧ (localization N ε) ^ (119 / 135 : ℝ) < (m:ℝ) ∧ (m:ℝ) ≤ 2 * (localization N ε) ^ (1 - delta ε)) := by intro hvc; exact hnotRP (fun q hq hqm => hvc.1 q hq hqm)); rw [if_neg hnot]; norm_num
    · rw [if_neg hblk]
  · have hLogHuge : ∀ᶠ N : ℝ in Filter.atTop, (10:ℝ) ^ 6 ≤ Real.log N := by rw [Filter.eventually_atTop]; refine ⟨Real.exp ((10:ℝ) ^ 6), fun N hN => ?_⟩; (have h := Real.log_le_log (Real.exp_pos _) hN); rwa [Real.log_exp] at h
    have hEv : ∀ᶠ N : ℝ in Filter.atTop, ∀ n ∈ window N ε, ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N) ≤ K2 * localization N ε / Real.log (localization N ε) ∧ |pairRemoved false true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ)) - singular n / Real.log N * pairRemoved true true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ))| ≤ 0.00000004 * scale N (localization N ε) n + ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, |weightedCofactors false N (localization N ε) (Mfun j N) n (wfun j N) - singular n / Real.log N * weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)| := by
      filter_upwards [hLogHuge, Filter.eventually_atTop.mpr ⟨Tw, hTw⟩, Filter.eventually_atTop.mpr ⟨TexA, hExA⟩, Filter.eventually_atTop.mpr ⟨ThiA, hHiA⟩, Filter.eventually_atTop.mpr ⟨TexB, hExB⟩, Filter.eventually_atTop.mpr ⟨TloB, hLoB⟩, Filter.eventually_atTop.mpr ⟨TloA, hLoA⟩, Filter.eventually_atTop.mpr ⟨Tlayer, hlayer⟩, Filter.eventually_atTop.mpr ⟨Tmb, hmb⟩] with N hLogHuge hTwN hExAN hHiAN hExBN hLoBN hLoAN hlayerN hmbN; intro n hn; rcases hTwN with ⟨hN2, hsmallN, hY1raw, hlog16, hAYraw⟩; (have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hN2); (have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hN2); (have hlogN1000 : 1000 ≤ Real.log N := by linarith); (have hlogNpos : 0 < Real.log N := Real.log_pos hN1); (have hlogYpos : 0 < Real.log (localization N ε) := Real.log_pos hY1raw); (have hYpos : 0 < localization N ε := lt_trans zero_lt_one hY1raw); (have hYlarge : (2:ℝ) ^ 15 < localization N ε := by (have hExpN : N ^ (1 / 4 : ℝ) = Real.exp ((Real.log N) / 4) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf); (have hY_ge : N ^ (1 / 4 : ℝ) ≤ localization N ε := by unfold localization; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)); (have hExp : Real.exp 250000 ≤ N ^ (1 / 4 : ℝ) := by rw [hExpN]; apply Real.exp_le_exp.mpr; linarith); (have hbig : (2:ℝ) ^ 15 < Real.exp 250000 := by (have := Real.add_one_le_exp 250000); (have hnum : (2:ℝ) ^ 15 < 250001 := by norm_num); linarith); linarith); (have hwpos : 0 < windowLength N ε := by unfold windowLength; exact Real.rpow_pos_of_pos hNpos _); (have h2Y : 2 * localization N ε ≤ N := le_trans (le_add_of_nonneg_right hwpos.le) hsmallN); (have hfirst0 := hmbN n hn); (have hfirst : (∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)) ≤ K2 * localization N ε / Real.log (localization N ε) := by simpa only [Mfun, Mbfun, wfun, vCfun] using hfirst0); (have hdec_false := pair_decomp_k7q2 ε N hε hε0 hN2 hlogN1000 hYlarge h2Y hAYraw n hn false (scale N (localization N ε) n) (hlayerN n hn false) (hExAN n hn) (hLoAN n hn) (hHiAN n hn)); (have hdec_true := pair_decomp_k7q2 ε N hε hε0 hN2 hlogN1000 hYlarge h2Y hAYraw n hn true ((localization N ε) / Real.log (localization N ε)) (hlayerN n hn true) (by simpa only [mul_div_assoc] using hExBN n hn) (by simpa only [mul_div_assoc] using (hLoBN n hn).1) (by simpa only [mul_div_assoc] using (hLoBN n hn).2)); (let c : ℝ := singular n / Real.log N); (let Xf : ℝ := pairRemoved false true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ))); (let Xt : ℝ := pairRemoved true true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ))); (let Sf : ℝ := ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, weightedCofactors false N (localization N ε) (Mfun j N) n (wfun j N)); (let St : ℝ := ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)); (let sc : ℝ := scale N (localization N ε) n); (have hdecF : |Xf - Sf| ≤ 0.00000002 * sc := by simpa only [Xf, Sf, sc, Mfun, Mbfun, wfun, vCfun] using hdec_false); (have hdecT : |Xt - St| ≤ 0.00000002 * (localization N ε / Real.log (localization N ε)) := by simpa only [Xt, St, Mfun, Mbfun, wfun, vCfun] using hdec_true); (have hc_nonneg : 0 ≤ c := by dsimp only [c]; exact div_nonneg (singular_nonneg n) hlogNpos.le); (have hscale_eq : c * (localization N ε / Real.log (localization N ε)) = sc := by dsimp only [c, sc, scale]; field_simp [hlogNpos.ne', hlogYpos.ne']; try ring); (have hSdiff : Sf - c * St = ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, (weightedCofactors false N (localization N ε) (Mfun j N) n (wfun j N) - c * weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)) := by dsimp only [Sf, St]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]); (have hStri : |Sf - c * St| ≤ ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, |weightedCofactors false N (localization N ε) (Mfun j N) n (wfun j N) - c * weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)| := by rw [hSdiff]; exact Finset.abs_sum_le_sum_abs _ _)
      have hcterm : |c * (Xt - St)| ≤ 0.00000002 * sc := by
        (have hmul := mul_le_mul_of_nonneg_left hdecT hc_nonneg); (have habs : |c * (Xt - St)| = c * |Xt - St| := by rw [abs_mul, abs_of_nonneg hc_nonneg]); rw [habs]; refine hmul.trans (le_of_eq ?_)
        calc c * (0.00000002 * (localization N ε / Real.log (localization N ε)))
            = 0.00000002 * (c * (localization N ε / Real.log (localization N ε))) := by ring
          _ = 0.00000002 * sc := by rw [hscale_eq]
      have htri : |Xf - c * Xt| ≤ |Xf - Sf| + |c * (Xt - St)| + |Sf - c * St| := by (have heq : Xf - c * Xt = (Xf - Sf) - c * (Xt - St) + (Sf - c * St) := by ring); rw [heq]; (have h1 : |(Xf - Sf) - c * (Xt - St) + (Sf - c * St)| ≤ |(Xf - Sf) - c * (Xt - St)| + |Sf - c * St| := by simpa [sub_eq_add_neg] using abs_add_le ((Xf - Sf) - c * (Xt - St)) (Sf - c * St)); (have h2 : |(Xf - Sf) - c * (Xt - St)| ≤ |Xf - Sf| + |c * (Xt - St)| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le (Xf - Sf) (-(c * (Xt - St)))); linarith
      have hmain : |Xf - c * Xt| ≤ 0.00000004 * sc + ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊, |weightedCofactors false N (localization N ε) (Mfun j N) n (wfun j N) - c * weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)| := by
        calc |Xf - c * Xt|
            ≤ |Xf - Sf| + |c * (Xt - St)| + |Sf - c * St| := htri
          _ ≤ 0.00000002 * sc + 0.00000002 * sc +
              ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
                |weightedCofactors false N (localization N ε) (Mfun j N) n (wfun j N) -
                  c * weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)| := by
              linarith [hdecF, hcterm, hStri]
          _ = 0.00000004 * sc +
              ∑ j ∈ range ⌈(4:ℝ) * Real.log N⌉₊,
                |weightedCofactors false N (localization N ε) (Mfun j N) n (wfun j N) -
                  c * weightedCofactors true N (localization N ε) (Mfun j N) n (wfun j N)| := by
              ring
      constructor
      · exact hfirst
      · simpa only [Xf, Xt, c, sc, Mfun, Mbfun, wfun, vCfun] using hmain
    exact Filter.eventually_atTop.mp hEv


/-- Jia page 283 display 59: exact type of Decomp578b.pair_rough_transfer.
CONDITIONAL ON the LEAFs pair_rough_transfer_reduction and Feed578bBlocks.lemma19_blocks_uniform.
The supplied Lemma 19 hypothesis is carried but not used, see lemma19_blocks_uniform. -/
theorem pair_rough_transfer_from_leaves (h19 : type_of% Decomp565d.lemma19_rough_input) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000005 * scale N (localization N ε) n <
          |pairRemoved false true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ)) -
            singular n / log N * pairRemoved true true N (localization N ε) n ((localization N ε) ^ delta ε) ((localization N ε) ^ (16 / 135 : ℝ))|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e₁, he₁, hred⟩ := pair_rough_transfer_reduction
  obtain ⟨e₂, he₂, hblk⟩ := lemma19_blocks_uniform
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro ε B hε hεe hB
  obtain ⟨K, K₂, M, w, hM, hw, hrough, T, hT⟩ := hred ε hε (hεe.trans_le (min_le_left _ _))
  obtain ⟨C, N₀, hC⟩ := hblk ε B hε (hεe.trans_le (min_le_right _ _)) hB K K₂ M w hM hw hrough
    ⟨T, fun N hN n hn => (hT N hN n hn).1⟩
  refine ⟨C, max N₀ T, ?_⟩
  intro N hN
  refine (count_transfer _ _ _ _
    (fun n hn => (hT N ((le_max_right _ _).trans hN) n hn).2)).trans ?_
  exact hC N ((le_max_left _ _).trans hN)

#print axioms pair_rough_transfer_reduction
#print axioms pair_rough_transfer_from_leaves
end
end LeanLab.Languasco2004.Feed578bPair
