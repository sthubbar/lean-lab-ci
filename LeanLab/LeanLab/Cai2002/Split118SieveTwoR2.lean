/-
P0044, Cai 2002, page 603, display 4.11: the LEAF leaf118TwoR_R2 of Split118SieveTwoRemainder.lean
proved as leaf118TwoR_R2_split118S3, statement word for word, from one smaller LEAF, the classical
bound of the sum of 1/φ(m) up to n by C (1 + log n). As in the paper, (e, d) > 1 with e = p1 p2 forces a
prime p ≥ N^{1/11} dividing d; each Li increment is at most 2 N^θ / e; the sum over e of 1/e with
p ∣ e is at most (1 + log N)/p; φ(p) φ(d/p) ≤ φ(d); and the sum of 1/(p (p - 1)) over p ≥ N^{1/11}
is at most 2 N^{-1/11}. So R2 ≪ N^{θ - 1/11} log² N ≤ N^{10/11} log² N.
AI wrote the Lean code, Claude, burst-20261209, session S3. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoRemainder
import LeanLab.Cai2002.Split118SieveTwoR2Phi
import LeanLab.Cai2002.Split118SieveTwoHuxley


open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- The Li increment over [a, b] is nonnegative for 2 ≤ a ≤ b. Proved. -/
theorem li118_inc_nonneg_S3R2 (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    0 ≤ li118 b - li118 a := by
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have hc (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact continuousOn_const.div
      (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1]))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hi := intervalIntegral.integral_add_adjacent_intervals (hc 2 a le_rfl ha) (hc a b ha hab)
  have hid : li118 b - li118 a = ∫ t in a..b, f t := by
    change (∫ t in (2 : ℝ)..b, f t) - (∫ t in (2 : ℝ)..a, f t) = _
    linarith
  rw [hid]
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  dsimp [f]
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

/-- Each Li increment of display 4.11 is at most 2 N^0.95 / e for e in E and N large.
Proved from li118_inc_le_H and leaf118TwoH_endpoint. -/
theorem li118_term_le_S3R2 :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ e ∈ caiE118Two N,
      |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| ≤
        2 * (N : ℝ) ^ (0.95 : ℝ) * (1 / (e : ℝ)) := by
  obtain ⟨N1, h1⟩ := leaf118TwoH_endpoint
  refine ⟨N1, fun N hN e he => ?_⟩
  obtain ⟨hep, h2e⟩ := h1 N hN e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hep
  have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hab : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e :=
    div_le_div_of_nonneg_right (by linarith) heR.le
  have hup := li118_inc_le_H _ _ h2e hab
  have hlo := li118_inc_nonneg_S3R2 _ _ h2e hab
  rw [abs_of_nonneg hlo]
  refine le_trans hup ?_
  have hdiff : (N : ℝ) / e - ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e =
      (N : ℝ) ^ (0.95 : ℝ) * (1 / (e : ℝ)) := by
    field_simp; ring
  rw [hdiff]
  have hl2 : Real.log 2 ≤ Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) :=
    Real.log_le_log (by norm_num) h2e
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hx : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) * (1 / (e : ℝ)) := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Display 4.11 setup: for e = p1 p2 in E with (e, d) > 1 and d ≠ 0 there is a prime
p ∣ d with p ≥ N^{1/11} and p ∣ e. Proved. -/
theorem common_prime_S3R2 (N : ℕ) (hN : 1 ≤ N) (d e : ℕ) (hd : d ≠ 0) (he : e ∈ caiE118Two N)
    (hc : ¬ Nat.Coprime e d) :
    ∃ p ∈ (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ)), p ∣ e := by
  classical
  simp only [caiE118Two, Finset.mem_filter] at he
  rcases he with ⟨_, p1, _, p2, _, hp1, hp2, heq, hz1, _, hz2, _, _⟩
  obtain ⟨p, hp, hpe, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  refine ⟨p, ?_, hpe⟩
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨⟨hp, hpd, hd⟩, ?_⟩
  rw [heq] at hpe
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : z1 N ≤ z2 N := by
    unfold z1 z2
    exact Real.rpow_le_rpow_of_exponent_le hNR (by norm_num)
  rcases (Nat.Prime.dvd_mul hp).mp hpe with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp hp1).mp h]; exact hz1
  · rw [(Nat.prime_dvd_prime_iff_eq hp hp2).mp h]; linarith

/-- For d ≠ 0, the sum of 1/e over e in E with (e, d) > 1 is at most the sum over primes
p ∣ d with p ≥ N^{1/11} of the sum of 1/e over e in E with p ∣ e. Proved. -/
theorem inner_le_S3R2 (N : ℕ) (hN : 1 ≤ N) (d : ℕ) (hd : d ≠ 0) :
    (∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d), (1 / (e : ℝ))) ≤
      ∑ p ∈ (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ)),
        ∑ e ∈ (caiE118Two N).filter (fun e => p ∣ e), (1 / (e : ℝ)) := by
  classical
  set P := (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ))
  set F := (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d)
  have h1 : (∑ e ∈ F, (1 / (e : ℝ))) ≤
      ∑ e ∈ F, ∑ p ∈ P, (if p ∣ e then (1 / (e : ℝ)) else 0) := by
    apply Finset.sum_le_sum
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨p, hp, hpe⟩ := common_prime_S3R2 N hN d e hd he.1 he.2
    have := Finset.single_le_sum (f := fun p => if p ∣ e then (1 / (e : ℝ)) else 0)
      (fun q _ => by positivity) hp
    simpa [hpe] using this
  rw [Finset.sum_comm] at h1
  refine le_trans h1 (Finset.sum_le_sum fun p _ => ?_)
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [Finset.mem_filter, F] at he ⊢
    exact ⟨he.1.1, he.2⟩
  · intro _ _ _; positivity

/-- Cai 2002 page 603, display 4.11, the sum over e in E divisible by a prime p.
Each such e is p m with 1 ≤ m ≤ N and distinct e give distinct m, so the sum of 1/e is
at most 1/p times the harmonic sum up to N, which is at most 1 + log N. Proved. -/
theorem prime_mult_S3R2 (N : ℕ) (p : ℕ) (hp : p.Prime) :
    (∑ e ∈ (caiE118Two N).filter (fun e => p ∣ e), (1 / (e : ℝ))) ≤
      (1 / (p : ℝ)) * (1 + Real.log N) := by
  classical
  have hH : (∑ i ∈ Finset.Icc 1 N, (1 / (i : ℝ))) ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
    simpa [one_div] using this
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set S := (caiE118Two N).filter (fun e => p ∣ e)
  have hrw : ∀ e ∈ S, (1 / (e : ℝ)) = (1 / (p : ℝ)) * (1 / ((e / p : ℕ) : ℝ)) := by
    intro e he
    have hpe : p ∣ e := (Finset.mem_filter.mp he).2
    obtain ⟨m, rfl⟩ := hpe
    rw [Nat.mul_div_cancel_left m hp.pos]
    push_cast
    rw [one_div_mul_one_div]
  rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hinj : Set.InjOn (fun e => e / p) (S : Set ℕ) := by
    intro a ha b hb hab
    have hpa : p ∣ a := (Finset.mem_filter.mp ha).2
    have hpb : p ∣ b := (Finset.mem_filter.mp hb).2
    exact (Nat.div_left_inj hpa hpb).mp hab
  rw [← Finset.sum_image (f := fun m : ℕ => (1 / (m : ℝ))) hinj]
  refine le_trans ?_ hH
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨e, he, rfl⟩ := hm
    have heE := (Finset.mem_filter.mp he).1
    have hpe := (Finset.mem_filter.mp he).2
    simp only [caiE118Two, Finset.mem_filter, Finset.mem_range] at heE
    obtain ⟨hle, p1, _, p2, _, hp1, hp2, heq, _⟩ := heE
    have hepos : 0 < e := by rw [heq]; exact Nat.mul_pos hp1.pos hp2.pos
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd hepos hpe) hp.pos
    · exact le_trans (Nat.div_le_self _ _) (by omega)
  · intro _ _ _; positivity


/-- Cai 2002 page 603, display 4.11, the sum of 1/φ(m) over m ≤ n. PROVED in burst-20261210 S4-p2 from
split118R2Phi, formerly a MEDIUM LEAF.
The classical bound: the sum over 1 ≤ m ≤ n of 1/φ(m) is O(1 + log n), from
m/φ(m) = the sum over d ∣ m of μ(d)²/φ(d) and the convergence of the sum of μ(d)²/(d φ(d)). -/
theorem leaf118TwoR_R2_totient_recip_S3R2 : ∃ C : ℝ, ∀ n : ℕ,
    (∑ m ∈ Finset.Icc 1 n, (1 / (Nat.totient m : ℝ))) ≤ C * (1 + Real.log n) :=
  leaf118TwoR_R2_totient_recip_split118R2Phi

/-- Telescoping: the sum over m ≤ k < m + j of 1/(k (k - 1)) is 1/(m - 1) - 1/(m + j - 1).
Proved. -/
theorem tele_S3R2 (m : ℕ) (hm : 2 ≤ m) (j : ℕ) :
    (∑ k ∈ Finset.Ico m (m + j), (1 / ((k : ℝ) * ((k : ℝ) - 1)))) =
      1 / ((m : ℝ) - 1) - 1 / ((m : ℝ) + j - 1) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    have h1 : (0 : ℝ) < (m : ℝ) + j - 1 := by have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith
    have h2 : (0 : ℝ) < (m : ℝ) + j := by linarith
    have h3 : (0 : ℝ) < (m : ℝ) + (j + 1) - 1 := by linarith
    have h4 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    field_simp
    ring

/-- Cai 2002 page 603, display 4.11, the tail over primes p ≥ N^{1/11}: for z ≥ 2 the sum
over primes z ≤ p ≤ n of 1/(p (p - 1)) is at most the telescoping sum over integers k ≥ z of
1/(k (k - 1)), which is at most 1/(z - 1) ≤ 2/z. Proved. -/
theorem prime_tail_S3R2 (z : ℝ) (hz : 2 ≤ z) (n : ℕ) :
    (∑ p ∈ (range (n + 1)).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ)),
      (1 / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ 2 / z := by
  set m := ⌈z⌉₊ with hm
  have hzm : z ≤ m := Nat.le_ceil z
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans hz hzm
    exact_mod_cast this
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hsub : (range (n + 1)).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ)) ⊆
      Finset.Ico m (m + (n + 1)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Ico]
    refine ⟨Nat.ceil_le.mpr hp.2.2, by omega⟩
  have hnn : ∀ k ∈ Finset.Ico m (m + (n + 1)), k ∉ (range (n + 1)).filter
      (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ)) → 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk _
    have : (m : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn) ?_
  rw [tele_S3R2 m hm2]
  have hpos : 0 ≤ 1 / ((m : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) := by
    have : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    apply div_nonneg zero_le_one; linarith
  have h1 : 1 / ((m : ℝ) - 1) ≤ 1 / (z - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (z - 1) ≤ 2 / z := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  linarith

/-- For a prime p and moduli d in [1, N], the sum over d divisible by p of 1/(p φ(d)) is at
most 1/(p (p - 1)) times the sum over m ≤ N of 1/φ(m), since φ(p) φ(d/p) ≤ φ(d). Proved. -/
theorem inner_p_S3R2 (N p : ℕ) (hp : p.Prime) (Ds : Finset ℕ) (hDs : ∀ d ∈ Ds, 1 ≤ d ∧ d ≤ N) :
    (∑ d ∈ Ds, (if p ∣ d then 1 / ((p : ℝ) * (Nat.totient d : ℝ)) else 0)) ≤
      (1 / ((p : ℝ) * ((p : ℝ) - 1))) *
        ∑ m ∈ Finset.Icc 1 N, (1 / (Nat.totient m : ℝ)) := by
  classical
  rw [← Finset.sum_filter]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hterm : ∀ d ∈ Ds.filter (fun d => p ∣ d),
      1 / ((p : ℝ) * (Nat.totient d : ℝ)) ≤
        (1 / ((p : ℝ) * ((p : ℝ) - 1))) * (1 / (Nat.totient (d / p) : ℝ)) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨m, hm⟩ := hd.2
    have hd1 := (hDs d hd.1).1
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hm; omega
      · exact h
    have hdm : d / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hp.pos
    rw [hdm]
    have hsup := Nat.totient_super_multiplicative p m
    rw [← hm, Nat.totient_prime hp] at hsup
    have hsupR : ((p : ℝ) - 1) * (Nat.totient m : ℝ) ≤ (Nat.totient d : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hsup
      push_cast [Nat.cast_sub hp.one_le] at this
      linarith
    have hphim : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm0
    have hpR : (0 : ℝ) < p := by linarith
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : (p : ℝ) * (((p : ℝ) - 1) * (Nat.totient m : ℝ)) ≤ (p : ℝ) * (Nat.totient d : ℝ) :=
      mul_le_mul_of_nonneg_left hsupR hpR.le
    linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity)
  have hinj : Set.InjOn (fun d => d / p) ((Ds.filter (fun d => p ∣ d) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have hpa : p ∣ a := (Finset.mem_filter.mp ha).2
    have hpb : p ∣ b := (Finset.mem_filter.mp hb).2
    exact (Nat.div_left_inj hpa hpb).mp hab
  rw [← Finset.sum_image (f := fun m : ℕ => (1 / (Nat.totient m : ℝ))) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨d, hd, rfl⟩ := hm
    rw [Finset.mem_filter] at hd
    have h1 := hDs d hd.1
    rw [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.2) hp.pos,
      le_trans (Nat.div_le_self _ _) h1.2⟩
  · intro _ _ _; positivity

/-- Cai 2002 page 603, display 4.11, the sum over moduli: swapping sums, the left side is at
most the sum over primes p ≥ N^{1/11} of 1/(p (p - 1)) times the sum over m ≤ N of 1/φ(m).
Unconditional now, since leaf118TwoR_R2_totient_recip_S3R2 is PROVED. -/
theorem moduli_S3R2 (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        (∑ p ∈ (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ)), (1 / (p : ℝ))) /
          (Nat.totient d : ℝ)) ≤
        K * ((N : ℝ) ^ (-(1 / 11 : ℝ)) * Real.log N) := by
  classical
  obtain ⟨C, hC⟩ := leaf118TwoR_R2_totient_recip_S3R2
  refine ⟨4 * max C 0, 2 ^ 11, fun N _ hN => ?_⟩
  have hNR : (2 : ℝ) ^ 11 ≤ N := by exact_mod_cast hN
  have hN3R : (3 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hz2 : 2 ≤ z1 N := by
    unfold z1
    have h2 : ((2 : ℝ) ^ 11) ^ (1 / 11 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) hNR (by norm_num)
  have hDN : ⌊caiD118Two N 0.95 B⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    unfold caiD118Two
    have hden : 1 ≤ Real.log N ^ B := Real.one_le_rpow hlog1 hB.le
    have hnum : (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ N := by
      calc (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = N := Real.rpow_one _
    exact le_trans (div_le_self (Real.rpow_nonneg hNpos.le _) hden) hnum
  set Ds := (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N)
  have hDs : ∀ d ∈ Ds, 1 ≤ d ∧ d ≤ N := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact ⟨this.1, le_trans this.2 hDN⟩
  set Q := (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ z1 N ≤ (p : ℝ))
  set H := ∑ m ∈ Finset.Icc 1 N, (1 / (Nat.totient m : ℝ))
  have stepA : ∀ d ∈ Ds,
      (∑ p ∈ (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ)), (1 / (p : ℝ))) /
          (Nat.totient d : ℝ) ≤
        ∑ p ∈ Q, (if p ∣ d then 1 / ((p : ℝ) * (Nat.totient d : ℝ)) else 0) := by
    intro d hd
    rw [Finset.sum_div, ← Finset.sum_filter]
    simp_rw [div_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      obtain ⟨⟨hpp, hpd, hd0⟩, hz⟩ := hp
      have := hDs d hd
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by have := Nat.le_of_dvd (by omega) hpd; omega, hpp, hz⟩, hpd⟩
    · intro _ _ _; positivity
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
  have hz0 : (0 : ℝ) < z1 N := by linarith
  have hzinv : 2 / z1 N = 2 * (N : ℝ) ^ (-(1 / 11 : ℝ)) := by
    unfold z1; rw [Real.rpow_neg hNpos.le]; ring
  have hHC : H ≤ max C 0 * (2 * Real.log N) := by
    refine le_trans (hC N) ?_
    calc C * (1 + Real.log N) ≤ max C 0 * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max C 0 * (2 * Real.log N) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
  calc _ ≤ ∑ d ∈ Ds, ∑ p ∈ Q, (if p ∣ d then 1 / ((p : ℝ) * (Nat.totient d : ℝ)) else 0) :=
        Finset.sum_le_sum stepA
    _ = ∑ p ∈ Q, ∑ d ∈ Ds, (if p ∣ d then 1 / ((p : ℝ) * (Nat.totient d : ℝ)) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ p ∈ Q, (1 / ((p : ℝ) * ((p : ℝ) - 1))) * H := by
        apply Finset.sum_le_sum
        intro p hp
        exact inner_p_S3R2 N p (Finset.mem_filter.mp hp).2.1 Ds hDs
    _ = (∑ p ∈ Q, (1 / ((p : ℝ) * ((p : ℝ) - 1)))) * H := by rw [Finset.sum_mul]
    _ ≤ (2 / z1 N) * (max C 0 * (2 * Real.log N)) :=
        mul_le_mul (prime_tail_S3R2 (z1 N) hz2 N) hHC hH0 (by positivity)
    _ = 4 * max C 0 * ((N : ℝ) ^ (-(1 / 11 : ℝ)) * Real.log N) := by rw [hzinv]; ring


/-- The arithmetic sum behind R2 of display 4.11, Cai 2002 page 603. Unconditional now, since
leaf118TwoR_R2_totient_recip_S3R2 is PROVED. -/
theorem arith_S3R2 (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          (1 / (e : ℝ)) / (Nat.totient d : ℝ)) ≤
        K * ((N : ℝ) ^ (-(1 / 11 : ℝ)) * Real.log N ^ 2) := by
  obtain ⟨K, N0, hK⟩ := moduli_S3R2 B hB
  refine ⟨2 * max K 0, max 3 N0, fun N he hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : N0 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log N with hL
  have step : ∀ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
      (fun d => Squarefree d ∧ Nat.Coprime d N),
      (∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          (1 / (e : ℝ)) / (Nat.totient d : ℝ)) ≤
        (1 + L) * ((∑ p ∈ (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ)),
          (1 / (p : ℝ))) / (Nat.totient d : ℝ)) := by
    intro d hd
    have hd0 : d ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      omega
    have hphi : (0 : ℝ) ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
    rw [← Finset.sum_div, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hphi
    refine le_trans (inner_le_S3R2 N hN1 d hd0) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have := prime_mult_S3R2 N p hpp
    linarith
  have hM : 0 ≤ (N : ℝ) ^ (-(1 / 11 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hB2 := hK N he hN0
  calc _ ≤ ∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
        (fun d => Squarefree d ∧ Nat.Coprime d N),
        (1 + L) * ((∑ p ∈ (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ)),
          (1 / (p : ℝ))) / (Nat.totient d : ℝ)) := Finset.sum_le_sum step
    _ = (1 + L) * ∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
        (fun d => Squarefree d ∧ Nat.Coprime d N),
        ((∑ p ∈ (d.primeFactors).filter (fun p : ℕ => z1 N ≤ (p : ℝ)),
          (1 / (p : ℝ))) / (Nat.totient d : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (1 + L) * (max K 0 * ((N : ℝ) ^ (-(1 / 11 : ℝ)) * L)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine le_trans hB2 ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hM (by linarith))
    _ ≤ 2 * max K 0 * ((N : ℝ) ^ (-(1 / 11 : ℝ)) * L ^ 2) := by
        have h1 : (1 + L) * L ≤ 2 * L ^ 2 := by nlinarith
        have h2 : 0 ≤ max K 0 * (N : ℝ) ^ (-(1 / 11 : ℝ)) := mul_nonneg hK0 hM
        nlinarith

/-- The exact statement of leaf118TwoR_R2 in Split118SieveTwoRemainder.lean, Cai 2002
page 603, display 4.11. Unconditional now, since
leaf118TwoR_R2_totient_recip_S3R2 is PROVED. -/
theorem leaf118TwoR_R2_split118S3 (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| /
            (Nat.totient d : ℝ)) ≤
        K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  obtain ⟨N1, h1⟩ := li118_term_le_S3R2
  obtain ⟨K, N2, h2⟩ := arith_S3R2 B hB
  refine ⟨2 * max K 0, max 1 (max N1 N2), fun N he hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hNpos : (0 : ℝ) < N := by linarith
  set A := (N : ℝ) ^ (0.95 : ℝ) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have step1 :
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - A) / e)| / (Nat.totient d : ℝ)) ≤
      2 * A * (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
          (fun d => Squarefree d ∧ Nat.Coprime d N),
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          (1 / (e : ℝ)) / (Nat.totient d : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e hemem
    have heE : e ∈ caiE118Two N := (Finset.mem_filter.mp hemem).1
    have ht := h1 N hN1 e heE
    have hphi : (0 : ℝ) ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right ht hphi
  have hS := h2 N he hN2
  set S := (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
          (fun d => Squarefree d ∧ Nat.Coprime d N),
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          (1 / (e : ℝ)) / (Nat.totient d : ℝ)) with hSdef
  have hlog : 0 ≤ Real.log N ^ 2 := pow_nonneg (Real.log_natCast_nonneg N) 2
  have hM : 0 ≤ (N : ℝ) ^ (-(1 / 11 : ℝ)) * Real.log N ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog
  have hS' : S ≤ max K 0 * ((N : ℝ) ^ (-(1 / 11 : ℝ)) * Real.log N ^ 2) :=
    le_trans hS (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
  have hexp : A * (N : ℝ) ^ (-(1 / 11 : ℝ)) ≤ (N : ℝ) ^ (10 / 11 : ℝ) := by
    rw [hA, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hNR (by norm_num)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  calc _ ≤ 2 * A * S := step1
    _ ≤ 2 * A * (max K 0 * ((N : ℝ) ^ (-(1 / 11 : ℝ)) * Real.log N ^ 2)) :=
        mul_le_mul_of_nonneg_left hS' (by positivity)
    _ = 2 * max K 0 * ((A * (N : ℝ) ^ (-(1 / 11 : ℝ))) * Real.log N ^ 2) := by ring
    _ ≤ 2 * max K 0 * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hexp hlog

end LeanLab.Cai2002
